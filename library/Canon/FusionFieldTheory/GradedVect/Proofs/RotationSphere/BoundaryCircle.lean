/-
The circle over the upper interval of the last time of a disc.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscEvaluation
import Canon.FusionFieldTheory.Proofs.Rotation.FramedPatches

/-!
# The boundary circles of discs

Read over the upper interval of the last time a disc is an annulus without critical points, and it
is the product with the interval of its slice, a circle coloured by the directions of the last
time on the frame.  The other faces of the boundary of the square carry no point.  So over the
boundary a disc is given by its circle.  Rotating the frame rotates only the colours of the circle.

## Main definitions

* `FusionFieldTheory.RotationSphere.boundaryCircle`: the circles, as a map of simplicial sets.

## Main results

* `FusionFieldTheory.RotationSphere.discMap_map_of_top`: **over the upper interval a disc is the
  product of its circle with the interval.**
* `FusionFieldTheory.RotationSphere.total_discMap_map_eq_empty`: the other faces are empty.
* `FusionFieldTheory.RotationSphere.invApp_smulApp_boundaryCircle`: turning and rotation agree.
* `FusionFieldTheory.RotationSphere.ι₀_spinFamily_forgetColour`: the ends of the deformation.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Function
  HigherCat Canon.Bordism CobordismLow Matrix
open CobordismLow.Local (unitIndex Index vertexMap labelMap)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions colouredFields forgetLast suspFamily suspGrid slice IsRegular)
open CobordismGeneral.Assembly (framesIso)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.RotationSphere

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom colouredFieldsModObj colouredFieldsIsModHom

variable {a b : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, Discs))

/-- The discs over a simplex with their framings. -/
def framedDiscs : StructuredFamily (framingStructure 2) 1 (fun i ↦ (unitIndex i).len) a :=
  isPlaced_discPatches.framed g

/-- The discs as simplices of bordisms with continuous parameters. -/
def framedDiscMap : discSimplices ⟶
    (Functor.uncurry.obj (continuousBord 2)).obj discIndex where
  app L := ↾fun σ ↦ framedDiscs (a := L.unop) ((TopCat.of Discs).toSSetObjEquiv L σ)
  naturality L _ f := ConcreteCategory.hom_ext _ _ fun σ ↦
    isPlaced_discPatches.framed_comp_map
      ((TopCat.of Discs).toSSetObjEquiv L σ) f.unop

/-- The discs with a frame as field are those with their framings. -/
theorem framedDiscMap_framesIso :
    framedDiscMap ≫ (framesIso 2).hom.app discIndex = discMap :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- A disc has the one label. -/
theorem mem_part_framedDiscs {β : Fin 1} {p : Point 2 a.len} :
    p ∈ (framedDiscs g).family.part β ↔ ∃ u : Fin 2 → ℝ, u ⬝ᵥ u < 3 ∧
      inclLinear 2 4 (discPosition (shrink u, (g p.2).1), discTimes (u, (g p.2).1)) = p.1 := by
  refine (discPatches.mem_piece_iff g (fun i ↦ discPatches.label i = β) p).trans ⟨?_, ?_⟩
  · rintro ⟨i, u, -, hu, he⟩
    exact ⟨u, hu, he⟩
  · rintro ⟨u, hu, he⟩
    exact ⟨(0 : Fin 1), u, Subsingleton.elim _ _, hu, he⟩

/-- The last time of a point of a disc is at least minus two, the first is at most one in absolute
value. -/
theorem times_of_mem_framedDiscs {β : Fin 1} {p : Point 2 a.len}
    (hp : p ∈ (framedDiscs g).family.part β) : |p.1.2 0| ≤ 1 ∧ -2 ≤ p.1.2 1 := by
  obtain ⟨u, -, he⟩ := (mem_part_framedDiscs g).1 hp
  rw [← he]
  refine ⟨abs_discTimes_zero_le u (g p.2), ?_⟩
  show -2 ≤ discTimes (u, (g p.2).1) 1
  simp only [discTimes, Matrix.cons_val_one, Matrix.cons_val_fin_one, dot_two]
  nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]

/-- Above its centre a disc has no critical point of the last time. -/
theorem surjects_framedDiscs {p : Point 2 a.len} (hp : p ∈ (framedDiscs g).family.total)
    (h : -2 < p.1.2 1) :
    SurjectsOntoTimesFrom (verticalTangent (framedDiscs g).family.total p) (Fin.last 1) := by
  obtain ⟨i, u, hu, he⟩ := (isPlaced_discPatches.mem_total_family_iff g p).1 hp
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have hne : u ⬝ᵥ u ≠ 0 := fun e ↦ by
    rw [← he, show (discPatches.point (0 : Fin 1) (u, g p.2)).2 1 = u ⬝ᵥ u - 2 from rfl] at h
    linarith
  have htan : verticalTangent (framedDiscs g).family.total p =
      (LinearMap.range (discPatches.deriv (0 : Fin 1) (u, g p.2)).toLinearMap).map
        (inclLinear 2 4).toLinearMap :=
    (congrArg (fun M ↦ verticalTangent M p) (isPlaced_discPatches.total_family g)).trans
      (isPlaced_discPatches.verticalTangent_piece g _ trivial hu he)
  intro w
  refine ⟨inclLinear 2 4 (discPatches.deriv (0 : Fin 1) (u, g p.2)
    ((w 1 / (2 * (u ⬝ᵥ u))) • u)), ?_, fun r hr ↦ ?_⟩
  · rw [htan]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
  · obtain rfl : r = 1 := le_antisymm (Fin.le_last r) hr
    rw [deriv_disc]
    show 2 * (u ⬝ᵥ ((w 1 / (2 * (u ⬝ᵥ u))) • u)) = w 1
    rw [dotProduct_smul, smul_eq_mul]
    field_simp

/-! ### The upper face -/

/-- The vertices of the upper face: both of the first time, the upper one of the last. -/
def topVertices : ∀ r : Fin 2, Fin ((unitIndex r).len + 1) →o Fin ((unitIndex r).len + 1) :=
  fun r ↦ if r = 1 then ⟨fun _ ↦ Fin.last _, fun _ _ _ ↦ le_rfl⟩ else OrderHom.id

/-- The map of the upper face. -/
def topHom : discIndex ⟶ discIndex :=
  (𝟙 _, Quiver.Hom.op fun i ↦ SimplexCategory.Hom.mk (topVertices i))

/-- The upper faces of discs. -/
def topMap : discSimplices ⟶ (Functor.uncurry.obj (continuousBord 2)).obj discIndex :=
  framedDiscMap ≫ (Functor.uncurry.obj (continuousBord 2)).map topHom

/-- The upper face of the discs over a simplex. -/
def topDiscs : StructuredFamily (framingStructure 2) 1 (fun i ↦ (unitIndex i).len) a :=
  (framedDiscs g).reindex (Bridge.toCanonGamma.map topHom.1).toFun topVertices (𝟙 a)

/-- The map of upper faces reads them. -/
theorem topMap_app {L : SimplexCategoryᵒᵖ} (σ : discSimplices.obj L) :
    (topMap.app L σ : StructuredFamily (framingStructure 2) 1 (fun i ↦ (unitIndex i).len) L.unop) =
      topDiscs ((TopCat.of Discs).toSSetObjEquiv L σ) :=
  Opens.gammaSpace_map_apply topHom _

/-- The intervals of the upper face: the last are the unit interval. -/
theorem intervals_topDiscs :
    (topDiscs g).family.intervals =
      suspGrid fun j ↦ (topDiscs g).family.intervals j.castSucc := by
  refine funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
  refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
  · show (-4 : ℝ) + ![6, 4] (1 : Fin 2) * ((topVertices 1 j : Fin 2) : ℕ) = 0
    simp [topVertices]
  · show (![-2, -3] (1 : Fin 2) : ℝ) + ![6, 4] (1 : Fin 2) * ((topVertices 1 j : Fin 2) : ℕ) = 1
    simp [topVertices]
    norm_num

/-- The points of the upper face: those of the disc over the unit interval of the last time. -/
theorem mem_part_topDiscs {β : Fin 1} {p : Point 2 a.len} :
    p ∈ (topDiscs g).family.part β ↔
      p.1.2 1 ∈ Ioo (0 : ℝ) 1 ∧ p ∈ (framedDiscs g).family.part β := by
  have hid : ∀ p : Point 2 a.len, (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) = p := fun p ↦
    Prod.ext rfl (by simp [Canon.TopologicalSimplex.map_id])
  have hbox : timeParam p ∈ (topDiscs g).family.intervals.box ↔
      p.1.2 1 ∈ Ioo (0 : ℝ) 1 ∧ p.1.2 0 ∈ Ioo (-4 : ℝ) 4 := by
    rw [intervals_topDiscs g, Slices.mem_box_suspGrid]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
    · have := h 0
      simp [topDiscs, StructuredFamily.reindex, BordismFamily.reindex, IntervalGrid.reindex,
        IntervalFamily.reindex, framedDiscs, Patches.IsPlaced.framed, Patches.IsPlaced.family,
        discGrid, topVertices, timeParam, Slices.dropPoint, Slices.dropVec] at this
      norm_num at this ⊢
      exact ⟨this.1, by linarith [this.2]⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [topDiscs, StructuredFamily.reindex, BordismFamily.reindex, IntervalGrid.reindex,
        IntervalFamily.reindex, framedDiscs, Patches.IsPlaced.framed, Patches.IsPlaced.family,
        discGrid, topVertices, timeParam, Slices.dropPoint, Slices.dropVec]
      exact ⟨h.1, by linarith [h.2]⟩
  show timeParam p ∈ (topDiscs g).family.intervals.box ∧ (∃ β', _ = some β ∧
    (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) ∈ (framedDiscs g).family.part β') ↔ _
  rw [hbox, hid]
  constructor
  · rintro ⟨⟨h₁, -⟩, β', -, hp⟩
    exact ⟨h₁, Subsingleton.elim β' β ▸ hp⟩
  · rintro ⟨h₁, hp⟩
    obtain ⟨h₂, h₃⟩ := abs_le.1 (times_of_mem_framedDiscs g hp).1
    refine ⟨⟨h₁, by constructor <;> linarith⟩, β, ?_, hp⟩
    obtain rfl : β = 0 := Subsingleton.elim _ _
    rfl

/-- The vectors on the upper face are those of the disc. -/
theorem vec_topDiscs {p : Point 2 a.len} (hp : p ∈ (topDiscs g).family.total)
    (hp' : p ∈ (framedDiscs g).family.total) :
    ((topDiscs g).str : Framing _).vec ⟨p, hp⟩ =
      ((framedDiscs g).str : Framing _).vec ⟨p, hp'⟩ :=
  congrArg ((framedDiscs g).str : Framing _).vec
    (Subtype.ext (Prod.ext rfl (by
      show Canon.TopologicalSimplex.map (𝟙 a) p.2 = p.2
      simp [Canon.TopologicalSimplex.map_id])))

/-- A point of the upper face, with its coordinates in the disc. -/
theorem exists_of_mem_topDiscs {p : Point 2 a.len} (hp : p ∈ (topDiscs g).family.total) :
    p.1.2 1 ∈ Ioo (0 : ℝ) 1 ∧ ∃ u : Fin 2 → ℝ, u ⬝ᵥ u = p.1.2 1 + 2 ∧
      inclLinear 2 4 (discPosition (shrink u, (g p.2).1), discTimes (u, (g p.2).1)) = p.1 := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  obtain ⟨h₁, hp'⟩ := (mem_part_topDiscs g).1 hβ
  obtain ⟨u, -, he⟩ := (mem_part_framedDiscs g).1 hp'
  refine ⟨h₁, u, ?_, he⟩
  rw [← he]
  show u ⬝ᵥ u = (u ⬝ᵥ u - 2) + 2
  ring

/-- The upper face has no critical point of the last time. -/
theorem isRegular_topDiscs : IsRegular (topDiscs g).family := fun p hp ↦ by
  have h := (exists_of_mem_topDiscs g hp).1.1
  show SurjectsOntoTimesFrom
    (verticalTangent ((framedDiscs g).family.reindex _ topVertices (𝟙 a)).total p) (Fin.last 1)
  rw [((framedDiscs g).family.isOpenPullback_reindex _ topVertices (𝟙 a)).verticalTangent_eq hp]
  exact surjects_framedDiscs g
    (((framedDiscs g).family.isOpenPullback_reindex _ topVertices (𝟙 a)).toBase ⟨p, hp⟩).2
    (show -2 < p.1.2 1 by linarith)

/-- Vectors of an orthonormal frame recover a vector from its products with them. -/
theorem sum_dot_smul {x : DiscData} (hx : IsDisc x) (w : Fin 2 → ℝ) :
    (w ⬝ᵥ x.2 0) • x.2 0 + (w ⬝ᵥ x.2 1) • x.2 1 = w := by
  have h : (Matrix.of x.2)ᵀ * Matrix.of x.2 = 1 :=
    mul_eq_one_comm.1 (Matrix.ext fun i j ↦ hx.2 i j : Matrix.of x.2 * (Matrix.of x.2)ᵀ = 1)
  have e : (Matrix.of x.2)ᵀ *ᵥ (Matrix.of x.2 *ᵥ w) = w := by rw [mulVec_mulVec, h, one_mulVec]
  conv_rhs => rw [← e]
  funext r
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- On the collar the vectors only see the direction: their position and first time are those of
the part of the frame across it, their last time is the part along it. -/
theorem vec_collar {p : Point 2 a.len} (hp : p ∈ (framedDiscs g).family.total)
    {u : Fin 2 → ℝ} (hu : 1 < u ⬝ᵥ u) (hu₃ : u ⬝ᵥ u < 3)
    (he : inclLinear 2 4 (discPosition (shrink u, (g p.2).1), discTimes (u, (g p.2).1)) = p.1)
    (j : Fin 2) :
    ((framedDiscs g).str : Framing _).vec ⟨p, hp⟩ j = inclLinear 2 4
      (discPosition ((g p.2).1.2 j - (shrink u ⬝ᵥ (g p.2).1.2 j) • shrink u, (g p.2).1),
        ![((g p.2).1.2 j - (shrink u ⬝ᵥ (g p.2).1.2 j) • shrink u) ⬝ᵥ (g p.2).1.1.2,
          shrink u ⬝ᵥ (g p.2).1.2 j]) := by
  refine (isPlaced_discPatches.vec_framing g ⟨p, hp⟩ (i := (0 : Fin 1)) hu₃ he j).trans ?_
  refine congrArg (inclLinear 2 4) ?_
  show discPatches.deriv (0 : Fin 1) (u, g p.2) (collarFrame u ((g p.2).1.2 j)) = _
  have hs := (Real.sqrt_pos.2 (one_pos.trans hu)).ne'
  have hw : (u ⬝ᵥ (g p.2).1.2 j / (u ⬝ᵥ u)) • u =
      (shrink u ⬝ᵥ (g p.2).1.2 j) • shrink u := by
    rw [shrink_collar hu.le, smul_dotProduct, smul_eq_mul, smul_smul]
    congr 1
    field_simp
    rw [Real.sq_sqrt (one_pos.trans hu).le]
  rw [deriv_disc, dot_collarFrame hu.le, fderiv_shrink_collarFrame hu, hw,
    shrink_collar hu.le, smul_dotProduct, smul_eq_mul]

/-- **The upper face is straight**: the product of its slice with the interval. -/
theorem suspFamily_slice_topDiscs :
    (suspFamily (slice (topDiscs g) (isRegular_topDiscs g)) :
      StructuredFamily (framingStructure 2) 1 (fun i ↦ (unitIndex i).len) a) = topDiscs g := by
  rw [Slices.suspFamily_slice]
  have hm : ∀ s, Slices.middle (topDiscs g).family.intervals s = 1 / 2 := fun s ↦ by
    rw [intervals_topDiscs g]
    simp [Slices.middle, Slices.suspGrid_one, Slices.unitIntervals, show Fin.last 1 = (1 : Fin 2)
      from rfl]
  have hmove : ∀ (p : Point 2 a.len) (u : Fin 2 → ℝ) (c : ℝ), 0 < c → c < 1 → 1 < u ⬝ᵥ u →
      inclLinear 2 4 (discPosition (shrink u, (g p.2).1), discTimes (u, (g p.2).1)) = p.1 →
      ∃ v : Fin 2 → ℝ, v ⬝ᵥ v = c + 2 ∧ shrink v = shrink u ∧
        inclLinear 2 4 (discPosition (shrink v, (g p.2).1), discTimes (v, (g p.2).1)) =
          (p.1.1, ![p.1.2 0, c]) := fun p u c h₀ h₁ hu he ↦ by
    have hs := (Real.sqrt_pos.2 (one_pos.trans hu)).ne'
    refine ⟨(√(c + 2) / √(u ⬝ᵥ u)) • u, ?_, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        div_mul_div_comm, Real.mul_self_sqrt (by linarith),
        Real.mul_self_sqrt (one_pos.trans hu).le, div_mul_cancel₀ _ (one_pos.trans hu).ne']
    · have hv : ((√(c + 2) / √(u ⬝ᵥ u)) • u) ⬝ᵥ ((√(c + 2) / √(u ⬝ᵥ u)) • u) = c + 2 := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          div_mul_div_comm, Real.mul_self_sqrt (by linarith),
          Real.mul_self_sqrt (one_pos.trans hu).le, div_mul_cancel₀ _ (one_pos.trans hu).ne']
      have e : shrink ((√(c + 2) / √(u ⬝ᵥ u)) • u) = shrink u := by
        rw [shrink_collar hu.le, shrink_collar (by linarith), hv, smul_smul]
        congr 1
        field_simp
      refine ⟨e, ?_⟩
      rw [← he, e]
      refine Prod.ext (funext fun r ↦ ?_) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      · by_cases hr : r < 4 <;> simp [inclLinear, hr]
      · show shrink _ ⬝ᵥ _ = shrink u ⬝ᵥ _
        rw [e]
      · show _ ⬝ᵥ _ - 2 = c
        rw [hv]
        ring
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext ?_
    (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · exact (Slices.straightGrid_eq_suspGrid _).trans (intervals_topDiscs g).symm
  · rw [Slices.mem_part_straighten_one, ← intervals_topDiscs g, hm, mem_part_topDiscs,
      mem_part_topDiscs]
    constructor
    · rintro ⟨hb, -, hp⟩
      have hb₁ : p.1.2 1 ∈ Ioo (0 : ℝ) 1 := by
        have := hb 1
        rw [intervals_topDiscs g] at this
        exact this
      refine ⟨hb₁, ?_⟩
      obtain ⟨u, -, he⟩ := (mem_part_framedDiscs g).1 hp
      have hu : u ⬝ᵥ u = 1 / 2 + 2 := by
        have := congrFun (congrArg Prod.snd he) 1
        simp [inclLinear, discTimes] at this
        rw [dot_two]
        linarith
      obtain ⟨v, hv, -, hvp⟩ := hmove ((p.1.1, ![p.1.2 0, 1 / 2]), p.2) u (p.1.2 1) hb₁.1 hb₁.2
        (by rw [hu]; norm_num) he
      refine (mem_part_framedDiscs g).2 ⟨v, by linarith [hb₁.2], hvp.trans ?_⟩
      exact Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    · rintro ⟨hb₁, hp⟩
      obtain ⟨u, -, he⟩ := (mem_part_framedDiscs g).1 hp
      have hu : u ⬝ᵥ u = p.1.2 1 + 2 := by
        have := congrFun (congrArg Prod.snd he) 1
        simp [inclLinear, discTimes] at this
        rw [dot_two]
        linarith
      obtain ⟨v, hv, -, hvp⟩ := hmove p u (1 / 2) (by norm_num) (by norm_num)
        (by linarith [hb₁.1]) he
      exact ⟨(topDiscs g).family.isBordismFamily β |>.mem_box _
        ((mem_part_topDiscs g).2 ⟨hb₁, hp⟩), ⟨by norm_num, by norm_num⟩,
        (mem_part_framedDiscs g).2 ⟨v, by linarith, hvp⟩⟩
  · obtain ⟨hb₁, u, hu, he⟩ := exists_of_mem_topDiscs g hp'
    obtain ⟨v, hv, hvu, hvp⟩ := hmove p u (1 / 2) (by norm_num) (by norm_num)
      (by linarith [hb₁.1]) he
    let q : Point 2 a.len :=
      ((p.1.1, ![p.1.2 0, Slices.middle (topDiscs g).family.intervals p.2]), p.2)
    have hqv : inclLinear 2 4 (discPosition (shrink v, (g q.2).1), discTimes (v, (g q.2).1)) =
        q.1 := by rw [show q.1 = (p.1.1, ![p.1.2 0, (1 / 2 : ℝ)]) by simp [q, hm]]; exact hvp
    have hq' : q ∈ (framedDiscs g).family.part 0 :=
      (mem_part_framedDiscs g).2 ⟨v, by linarith, hqv⟩
    have hq : q ∈ (topDiscs g).family.total :=
      BordismFamily.mem_total_of_mem_part _ ((mem_part_topDiscs g).2
        ⟨by simp [q, hm]; norm_num, hq'⟩)
    have hp₀ : p ∈ (framedDiscs g).family.total :=
      BordismFamily.mem_total_of_mem_part _ ((mem_part_framedDiscs g (β := 0)).2
        ⟨u, by linarith [hb₁.2], he⟩)
    rw [Slices.vec_straighten_one _ _ hp hq, vec_topDiscs g hp' hp₀,
      vec_topDiscs g hq (BordismFamily.mem_total_of_mem_part _ hq')]
    have hv₁ : ∀ j, _ = _ := vec_collar g (BordismFamily.mem_total_of_mem_part _ hq')
      (u := v) (by linarith) (by linarith) hqv
    have hu₁ : ∀ j, _ = _ := vec_collar g hp₀ (u := u) (by linarith [hb₁.1])
      (by linarith [hb₁.2]) he
    have hframe : ∀ j, ((framedDiscs g).str : Framing _).vec
          ⟨q, BordismFamily.mem_total_of_mem_part _ hq'⟩ j =
        ((framedDiscs g).str : Framing _).vec ⟨p, hp₀⟩ j := fun j ↦ by
      rw [hv₁, hu₁, hvu]
    generalize hf : ((framedDiscs g).str : Framing _).vec ⟨p, hp₀⟩ = f at hu₁ hframe
    generalize ((framedDiscs g).str : Framing _).vec
      ⟨q, BordismFamily.mem_total_of_mem_part _ hq'⟩ = f' at hv₁ hframe
    obtain rfl : f' = f := funext hframe
    have hsum : (f' 0).2 1 • f' 0 + (f' 1).2 1 • f' 1 = (0, ![0, 1]) := by
      set x := (g p.2).1
      set w := shrink u
      have hw : w ⬝ᵥ w = 1 := by
        rw [show w = _ from shrink_collar (by linarith [hb₁.1]), smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt (by linarith [hb₁.1]), inv_mul_cancel₀ (by linarith [hb₁.1])]
      have hd := sum_dot_smul (g p.2).2 w
      have hsq : (w ⬝ᵥ x.2 0) * (w ⬝ᵥ x.2 0) + (w ⬝ᵥ x.2 1) * (w ⬝ᵥ x.2 1) = 1 := by
        have := congrArg (w ⬝ᵥ ·) hd
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
        exact this.trans hw
      have hzero : (w ⬝ᵥ x.2 0) • (x.2 0 - (w ⬝ᵥ x.2 0) • w) +
          (w ⬝ᵥ x.2 1) • (x.2 1 - (w ⬝ᵥ x.2 1) • w) = 0 := by
        have e : ((w ⬝ᵥ x.2 0) * (w ⬝ᵥ x.2 0) + (w ⬝ᵥ x.2 1) * (w ⬝ᵥ x.2 1)) • w = w := by
          rw [hsq, one_smul]
        linear_combination (norm := module) hd - e
      have hb : ∀ j, (f' j).2 1 = w ⬝ᵥ x.2 j := fun j ↦ by rw [hu₁]; rfl
      rw [hb, hb, hu₁, hu₁, ← map_smul, ← map_smul, ← map_add]
      refine (congrArg (inclLinear 2 4) (Prod.ext ?_ ?_ :
        _ = ((0 : Fin 4 → ℝ), (![0, 1] : Fin 2 → ℝ)))).trans ?_
      · funext r
        have h0 := congrFun hzero 0
        have h1 := congrFun hzero 1
        simp at h0 h1
        simp [discPosition]
        linear_combination x.1.1 0 r * h0 + x.1.1 1 r * h1
      · have h0 := congrArg (· ⬝ᵥ x.1.2) hzero
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at h0
        refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
        · simpa using h0
        · simpa using hsq
      · exact Prod.ext (funext fun r ↦ by by_cases hr : r < 4 <;> simp [inclLinear, hr]) rfl
    have hone : (f' 0).2 1 ^ 2 + (f' 1).2 1 ^ 2 = 1 := by
      have := congrFun (congrArg Prod.snd hsum) 1
      simpa [sq] using this
    funext i
    rw [Slices.upperFrame_straightTime_one _ _ (by rw [hone]; norm_num)]
    have h₁ := congrArg Prod.fst hsum
    have h₀ := congrFun (congrArg Prod.snd hsum) 0
    simp only [Prod.fst_add, Prod.smul_fst] at h₁
    simp at h₀
    rw [hone, h₁, h₀]
    refine Prod.ext (by simp) (funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩))

/-! ### The circles -/

/-- The upper faces among the bordisms without critical points of the last time. -/
def topRegular : discSimplices ⟶
    (Slices.regularSub (framingStructure 2)).toDiagram.obj discIndex where
  app L := ↾fun σ ↦ ⟨topMap.app L σ, by
    show IsRegular (topMap.app L σ : StructuredFamily (framingStructure 2) 1
      (fun i ↦ (unitIndex i).len) L.unop).family
    rw [topMap_app]
    exact isRegular_topDiscs _⟩
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (NatTrans.naturality_apply topMap f σ)

/-- **The boundary circles of discs**, coloured by the last times of their frames. -/
def boundaryCircle : discSimplices ⟶ (colouredFields Directions).obj discIndex :=
  topRegular ≫ Slices.ofRegular discIndex

/-- The product of the circle with the interval is the upper face. -/
theorem boundaryCircle_suspension :
    boundaryCircle ≫ Slices.suspension.app discIndex = topMap := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  have h : ∀ (τ : StructuredFamily (framingStructure 2) 1 (fun i ↦ (unitIndex i).len) L.unop)
      (hτ : IsRegular τ.family) (_ : τ = topDiscs ((TopCat.of Discs).toSSetObjEquiv L σ)),
      (suspFamily (slice τ hτ) :
        StructuredFamily (framingStructure 2) 1 (fun i ↦ (unitIndex i).len) L.unop) = τ := by
    rintro τ hτ rfl
    exact suspFamily_slice_topDiscs _
  exact h _ _ (topMap_app σ)

/-- The product of the circle with the interval, with a frame as field, is the upper face of the
disc. -/
theorem boundaryCircle_fieldProduct :
    boundaryCircle ≫ fieldProduct.app discIndex =
      discMap ≫ (fieldBord (frameType 2 2)).map topHom := by
  rw [fieldProduct, NatTrans.comp_app, ← Category.assoc, boundaryCircle_suspension, topMap,
    ← framedDiscMap_framesIso, Category.assoc, Category.assoc, (framesIso 2).hom.naturality]

/-- A map out of the square using only the upper vertex of the last time factors through the
upper face. -/
theorem topHom_comp {d : Index 2} (z : discIndex ⟶ d)
    (hz : ∀ j, vertexMap z 1 j = Fin.last _) : topHom ≫ z = z := by
  refine Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))))
  show topVertices i (vertexMap z i j) = vertexMap z i j
  fin_cases i
  · rfl
  · exact (hz j).symm

/-- **Over the upper interval a disc is the product of its circle with the interval.** -/
theorem discMap_map_of_top {d : Index 2} (z : discIndex ⟶ d)
    (hz : ∀ j, vertexMap z 1 j = Fin.last _) :
    discMap ≫ (fieldBord (frameType 2 2)).map z =
      boundaryCircle ≫ (colouredFields Directions).map z ≫ fieldProduct.app d := by
  rw [fieldProduct.naturality, ← Category.assoc, boundaryCircle_fieldProduct, Category.assoc,
    ← Functor.map_comp, topHom_comp z hz]

/-- **The other faces of the boundary carry no point of a disc.** -/
theorem total_discMap_map_eq_empty {d : Index 2} (z : discIndex ⟶ d)
    (hz : Local.face z ∈ Local.boundary 1 unitIndex) (h₀ : vertexMap z 1 0 = 0)
    {L : SimplexCategoryᵒᵖ} (σ : discSimplices.obj L) :
    (StructuredFamily.family (((fieldBord (frameType 2 2)).map z).app L (discMap.app L σ) :
      StructuredFamily (fieldStructure (frameType 2 2)) _ _ L.unop)).total = ∅ := by
  rw [CobordismLow.Opens.fieldBord_map_apply]
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨β, hbox, β', hφ, hp'⟩ := mem_iUnion.1 hp
  obtain ⟨ht₀, ht₁⟩ := times_of_mem_framedDiscs ((TopCat.of Discs).toSSetObjEquiv L σ)
    (show (p.1, Canon.TopologicalSimplex.map (𝟙 L.unop) p.2) ∈
      (framedDiscs ((TopCat.of Discs).toSSetObjEquiv L σ)).family.part β' from hp')
  have hI : ∀ r : Fin 2, p.1.2 r ∈ Ioo (-4 + ![6, 4] r * ((vertexMap z r 0 : Fin 2) : ℕ) : ℝ)
      (![-2, -3] r + ![6, 4] r * ((vertexMap z r (Fin.last _) : Fin 2) : ℕ)) := fun r ↦ hbox r
  refine hz (Prod.ext (funext fun r ↦ Finset.eq_univ_of_forall fun x ↦ ?_)
    (Finset.eq_univ_of_forall fun x ↦ ?_))
  · obtain ⟨h₁, h₂⟩ := hI r
    have hlt : vertexMap z r 0 = 0 ∧ vertexMap z r (Fin.last _) = Fin.last _ := by
      change (vertexMap z r 0 : Fin 2) = 0 ∧ (vertexMap z r (Fin.last _) : Fin 2) = 1
      rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
      · obtain ⟨e₁, e₂⟩ := abs_le.1 ht₀
        generalize vertexMap z 0 0 = x₀ at h₁
        generalize vertexMap z 0 (Fin.last _) = x₁ at h₂
        change Fin 2 at x₀ x₁
        fin_cases x₀ <;> fin_cases x₁ <;> simp at h₁ h₂ ⊢ <;> linarith
      · refine ⟨h₀, ?_⟩
        generalize vertexMap z 1 (Fin.last _) = x₁ at h₂
        change Fin 2 at x₁
        fin_cases x₁ <;> simp at h₂ ⊢
        linarith
    change Fin 2 at x
    fin_cases x
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, hlt.1⟩
    · exact Finset.mem_image.2 ⟨Fin.last _, Finset.mem_univ _, hlt.2⟩
  · obtain rfl : x = 0 := Subsingleton.elim _ _
    obtain rfl : β' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine Local.mem_labels.2 fun h ↦ ?_
    change finSuccEquiv _ (labelMap (m := d.1) (a := d.2) z (Fin.succ (0 : Fin 1))) = some β at hφ
    rw [h] at hφ
    simp at hφ

/-- Products with the interval determine the coloured curves of the square. -/
theorem injective_fieldProduct_app {L : SimplexCategoryᵒᵖ} :
    Injective ((fieldProduct.app discIndex).app L) := by
  intro x y h
  have hs : (Slices.suspension.app discIndex).app L x = (Slices.suspension.app discIndex).app L y :=
    ((isIso_iff_bijective (((framesIso 2).hom.app discIndex).app L)).1 inferInstance).1 h
  have e := fun x : ((colouredFields Directions).obj discIndex).obj L ↦
    Slices.slice_suspFamily (k := fun i ↦ (unitIndex i).len) (a := L.unop) x
  refine (e x).symm.trans (Eq.trans ?_ (e y))
  have key : ∀ (τ τ' : StructuredFamily (framingStructure 2) 1 (fun i ↦ (unitIndex i).len) L.unop)
      (hτ : IsRegular τ.family) (hτ' : IsRegular τ'.family), τ = τ' →
      slice τ hτ = slice τ' hτ' := by
    rintro τ _ _ _ rfl
    rfl
  exact key _ _ _ _ hs

/-- **The circle of the turned disc is the standard circle with rotated colours.** -/
theorem invApp_smulApp_boundaryCircle {L : SimplexCategoryᵒᵖ} (g : planeRotations.obj L) :
    smulApp planeRotations ((colouredFields Directions).obj discIndex) (invApp planeRotations g)
        (boundaryCircle.app L ((SSet.const standardDiscVertex : planeRotations ⟶ _).app L g)) =
      boundaryCircle.app L (spinStart.app L g) := by
  refine injective_fieldProduct_app ?_
  have e := fun x ↦ ConcreteCategory.congr_hom
    (NatTrans.congr_app boundaryCircle_fieldProduct L) x
  refine ((isModHom_iff_smulApp _ _ _ _).1 (isModHom_fieldProduct discIndex) L _ _).trans ?_
  refine (congrArg (smulApp planeRotations _ _) (e _)).trans (Eq.trans ?_ (e _).symm)
  refine ((isModHom_iff_smulApp _ _ _ _).1 (planeFramesIsModHom _ _ topHom) L _ _).symm.trans ?_
  exact congrArg (((fieldBord (frameType 2 2)).map topHom).app L) (invApp_smulApp_discMap g)

/-- **At the start of the deformation the circle without colours is the standard one.** -/
theorem ι₀_spinFamily_forgetColour :
    SSet.ι₀ ≫ spinFamily ≫ boundaryCircle ≫ forgetColour.app discIndex =
      SSet.const ((forgetColour.app discIndex).app (op ⦋0⦌)
        (boundaryCircle.app (op ⦋0⦌) standardDiscVertex)) := by
  have h : spinStart ≫ boundaryCircle ≫ forgetColour.app discIndex =
      SSet.const standardDiscVertex ≫ boundaryCircle ≫ forgetColour.app discIndex := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun g ↦ ?_
    exact (congrArg ((forgetColour.app discIndex).app L)
      (invApp_smulApp_boundaryCircle g).symm).trans (forgetColour_smulApp discIndex L _ _)
  rw [← Category.assoc SSet.ι₀, ← spinStart, h, SSet.const_comp]
  rfl

/-- At the end of the deformation the circle without colours is the standard one. -/
theorem ι₁_spinFamily_forgetColour :
    SSet.ι₁ ≫ spinFamily ≫ boundaryCircle ≫ forgetColour.app discIndex =
      (SSet.const ((forgetColour.app discIndex).app (op ⦋0⦌)
        (boundaryCircle.app (op ⦋0⦌) standardDiscVertex)) : planeRotations ⟶ _) := by
  rw [← Category.assoc SSet.ι₁, ι₁_spinFamily, SSet.const_comp]
  rfl

end FusionFieldTheory.RotationSphere

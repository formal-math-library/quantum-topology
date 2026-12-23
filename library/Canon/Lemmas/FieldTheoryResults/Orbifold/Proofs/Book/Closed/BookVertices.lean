/-
The vertices of the system of tetrahedra of an open book.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BindingClasses
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedWeights

/-!
# The vertices of the system of an open book

All vertices of the system of an open book lie on the binding, at the corners of the hexagon and
at the ends of the slits.  They are six and two for each component, all inside, so their weights
multiply to `φ⁴` to the number of components plus three.

## Main definitions

* `FieldTheoryResults.Orbifold.boundCorner`: the places of the vertices on the page.

## Main results

* `FieldTheoryResults.Orbifold.card_vertexPoints_system`: the number of vertices.
* `FieldTheoryResults.Orbifold.systemFactor_system`: their weights.
-/

open Set Function
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open ReshetikhinTuraev (Component)
open CategoryTheory
open scoped Manifold ContDiff

universe w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-! ### The places on the page -/

/-- The corners of the hexagon, in a numbering. -/
def hexCorner (n : ℕ) : Fin 6 → Vertex n :=
  ![.top, .leftUp, .leftDown, .bottom, .rightDown, .rightUp]

/-- An end of a slit. -/
def slitEnd (k : Fin n) (b : Bool) : Vertex n :=
  bif b then .rightEnd k else .leftEnd k

/-- Every vertex is a corner of the hexagon or an end of a slit. -/
theorem exists_hexCorner_or_slitEnd (v : Vertex n) :
    (∃ j, hexCorner n j = v) ∨ ∃ k b, slitEnd k b = v := by
  cases v with
  | top => exact .inl ⟨0, rfl⟩
  | leftUp => exact .inl ⟨1, rfl⟩
  | leftDown => exact .inl ⟨2, rfl⟩
  | bottom => exact .inl ⟨3, rfl⟩
  | rightDown => exact .inl ⟨4, rfl⟩
  | rightUp => exact .inl ⟨5, rfl⟩
  | leftEnd k => exact .inr ⟨k, false, rfl⟩
  | rightEnd k => exact .inr ⟨k, true, rfl⟩

/-- The offset of an end of a slit from its middle. -/
def endOffset (b : Bool) : ℂ :=
  slitDir * ((bif b then 1 / 20 else -(1 / 20) : ℝ) : ℂ)

/-- An end lies a twentieth from the middle. -/
theorem norm_endOffset (b : Bool) : ‖endOffset b‖ = 1 / 20 := by
  rw [endOffset, norm_mul, norm_slitDir, one_mul, Complex.norm_real]
  cases b <;> norm_num

/-- The two ends are apart. -/
theorem endOffset_injective : Injective endOffset := fun b b' e => by
  have h := Complex.ofReal_injective (mul_left_cancel₀ slitDir_ne_zero e)
  cases b <;> cases b' <;> norm_num at h <;> rfl

/-- The place of a corner of the hexagon on the rim. -/
def rimCorner (n : ℕ) (j : Fin 6) : ℂ :=
  straighten n (position (fun _ => 0) (hexCorner n j))

/-- The corners of the hexagon are apart. -/
theorem rimCorner_injective : Injective (rimCorner n) := fun i j e => by
  have h := straighten_injective n e
  have hp := one_lt_peak n
  have hw := halfWide_pos n
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | (exfalso
         have h₁ := congrArg Complex.re h
         have h₂ := congrArg Complex.im h
         simp [hexCorner, position] at h₁ h₂
         linarith)

/-- The corners of the hexagon go to the circle of the page. -/
theorem norm_rimCorner (n : ℕ) (j : Fin 6) : ‖rimCorner n j + 9‖ = (n : ℝ) + 9 := by
  rw [rimCorner, (norm_straighten_add_nine_le_iff n _).2]
  have hp := one_lt_peak n
  have hw := halfWide_pos n
  have hp' : 1 / peak n < 1 := by rw [div_lt_one] <;> linarith
  fin_cases j <;>
    simp [hexSize, hexCorner, position, abs_of_pos hw, hw.ne', abs_of_pos (one_pos.trans hp),
      (one_pos.trans hp).ne', mul_div_cancel₀ _ hw.ne']

variable {N : ℕ} {w : List (Fin (n - 1) × Bool)} {tri : Fin N → Fin 3 → Vertex n} {s : ℝ}

/-- The weight of a corner of a triangle at itself is one. -/
theorem weight_vertex_self {i : Fin N} (hi : Injective (tri i)) (l : Fin 3) :
    weight tri i (stdSimplex.vertex l) (tri i l) = 1 := by
  rw [Triangulates.weight_corner hi]
  simp [stdSimplex.vertex]

/-- The weight of a corner of a triangle elsewhere is zero. -/
theorem weight_vertex_of_ne {i : Fin N} {l : Fin 3} {v : Vertex n}
    (hv : tri i l ≠ v) : weight tri i (stdSimplex.vertex l) v = 0 := by
  by_contra h
  obtain ⟨l', hl', hne⟩ := exists_corner h
  refine hne ?_
  simp [stdSimplex.vertex, show l' ≠ l from fun e => hv (e ▸ hl')]

/-- A corner of a stage at a corner of the hexagon is at its place on the rim. -/
theorem stage_hexCorner (h : Triangulates (centres w s) tri) {i : Fin N} {l : Fin 3} {j : Fin 6}
    (hl : tri i l = hexCorner n j) :
    (stage h i (stdSimplex.vertex l) : ℂ) = rimCorner n j := by
  have hi := h.tri_injective i
  obtain ⟨e, he, hej⟩ : ∃ e ∈ rimEdges n, e.1 = hexCorner n j := by
    fin_cases j <;> simp [rimEdges, hexCorner]
  have h1 := hej.symm ▸ hl ▸ weight_vertex_self hi l
  have h2 : weight tri i (stdSimplex.vertex l) e.2 = 0 :=
    weight_vertex_of_ne (by rw [hl, ← hej]; exact ne_of_mem_rimEdges he)
  have hq : OnEdge tri i (stdSimplex.vertex l) e.1 e.2 := by
    show _ + _ = _
    rw [h1, h2, add_zero]
  obtain ⟨a, a'⟩ := h.lift_of_rim he hq
  have hpt : lift (centres w s) tri i (stdSimplex.vertex l) = rimCorner n j := by
    rw [a, hq.point_eq (ne_of_mem_rimEdges he), h1, h2, one_smul, zero_smul, add_zero, hej,
      rimCorner]
    fin_cases j <;> rfl
  rw [stage_apply, stagePoint, (norm_turnInv_add_nine w s _).2 a', hpt]

/-- A corner of a stage at an end of a slit is at that end. -/
theorem stage_slitEnd (h : Triangulates (centres w s) tri) {i : Fin N} {l : Fin 3} {k : Fin n}
    {b : Bool} (hl : tri i l = slitEnd k b) :
    (stage h i (stdSimplex.vertex l) : ℂ) = k.val + endOffset b := by
  have hi := h.tri_injective i
  have hw : weight tri i (stdSimplex.vertex l) (.leftEnd k) = (bif b then 0 else 1) ∧
      weight tri i (stdSimplex.vertex l) (.rightEnd k) = bif b then 1 else 0 := by
    cases b
    · exact ⟨(show tri i l = .leftEnd k from hl) ▸ weight_vertex_self hi l,
        weight_vertex_of_ne (by simp [hl, slitEnd])⟩
    · exact ⟨weight_vertex_of_ne (by simp [hl, slitEnd]),
        (show tri i l = .rightEnd k from hl) ▸ weight_vertex_self hi l⟩
  obtain ⟨a, a'⟩ := h.lift_of_slit (i := i) (q := stdSimplex.vertex l) (k := k) (by
    show _ + _ = _
    rw [hw.1, hw.2]
    cases b <;> norm_num)
  have e := turn_near w k s (o := lift (centres w s) tri i (stdSimplex.vertex l) - centres w s k)
    (by rw [a']; norm_num)
  rw [add_sub_cancel, ← turnInv_eq_iff] at e
  have hch : ∀ (β : Bool) (x : ℝ), x = 1 / 20 ∨ x = -(1 / 20) → opened β (x : ℂ) = 0 := by
    intro β x hx
    have hc : chord x = 0 := by rcases hx with rfl | rfl <;> simp [chord] <;> norm_num
    simp [opened, rise_zero, hc]
  rw [stage_apply, stagePoint, e, a, add_sub_cancel_left, hw.1, hw.2, endOffset]
  congr 1
  congr 1
  cases b <;> apply Complex.ext <;> norm_num <;>
    first
      | exact (by simpa using hch (side tri i k) (1 / 20) (.inl rfl))
      | exact (by simpa using hch (side tri i k) (-(1 / 20)) (.inr rfl))

/-- The places of the vertices on the page, by the corner of the hexagon or the slot and end. -/
def boundCorner : Fin 6 ⊕ (Fin n × Bool) → ℂ :=
  Sum.elim (rimCorner n) fun y => y.1.val + endOffset y.2

/-- A corner of a stage is at the place of a vertex. -/
theorem exists_boundCorner_eq_stage (h : Triangulates (centres w s) tri) (i : Fin N) (l : Fin 3) :
    ∃ x : Fin 6 ⊕ (Fin n × Bool), (stage h i (stdSimplex.vertex l) : ℂ) = boundCorner x := by
  rcases exists_hexCorner_or_slitEnd (tri i l) with ⟨j, hj⟩ | ⟨k, b, hk⟩
  · exact ⟨.inl j, stage_hexCorner h hj.symm⟩
  · exact ⟨.inr (k, b), stage_slitEnd h hk.symm⟩

/-- Every vertex is a corner of a triangle of the row. -/
theorem exists_row_eq (x : Fin 6 ⊕ (Fin n × Bool)) :
    ∃ (a : Index n) (l : Fin 3), row a l = x.elim (hexCorner n) fun y => slitEnd y.1 y.2 := by
  rcases x with j | ⟨k, b⟩
  · fin_cases j
    · exact ⟨.inr (.inr true), 2, rfl⟩
    · exact ⟨.inr (.inr false), 1, rfl⟩
    · exact ⟨.inr (.inr false), 2, rfl⟩
    · exact ⟨.inr (.inr false), 0, rfl⟩
    · exact ⟨.inr (.inr true), 0, rfl⟩
    · exact ⟨.inr (.inr true), 1, rfl⟩
  · cases b
    · exact ⟨.inl (k, true), 0, rfl⟩
    · exact ⟨.inl (k, true), 1, rfl⟩

variable (w) in
/-- A corner of the row at each place. -/
theorem exists_tri_eq_boundCorner (x : Fin 6 ⊕ (Fin n × Bool)) :
    ∃ (i : Fin (4 * (n + 1))) (l : Fin 3),
      ((bookSchedule w).tri 0 i (stdSimplex.vertex l) : ℂ) = boundCorner x ∧
        (bookSchedule w).tri 0 i (stdSimplex.vertex l) ∉ innerPage n := by
  obtain ⟨a, l, hl⟩ := exists_row_eq x
  let hr := bookSchedule w
  set σ := turnover (after (rowTable n) ((bookFlips w).take 0) (number n a)).2
  obtain ⟨l', rfl⟩ := σ.surjective l
  refine ⟨number n a, l', ?_⟩
  have htri : anticlockwise (after (rowTable n) ((bookFlips w).take 0) (number n a)) (σ l') =
      row a (σ l') := by
    simp [σ, after_nil, anticlockwise_rowTable, rowStage]
  rw [show hr.tri 0 (number n a) (stdSimplex.vertex l') =
      Model.stage (hr.isStage_start (Nat.zero_le _)) (number n a) (stdSimplex.vertex (σ l')) by
    rw [← stdSimplex.map_vertex]
    exact hr.motion_tri (Nat.zero_le _) _ _]
  rcases x with j | ⟨k, b⟩
  · have e := stage_hexCorner (hr.isStage_start (Nat.zero_le _)) (htri.trans hl)
    exact ⟨e, fun hin => hin.1.ne (by rw [e]; exact norm_rimCorner n j)⟩
  · have e := stage_slitEnd (hr.isStage_start (Nat.zero_le _)) (htri.trans hl)
    refine ⟨e, fun hin => ?_⟩
    have := hin.2 k
    rw [e] at this
    simp [norm_endOffset] at this

/-- A corner of a stage is off the inside of the page. -/
theorem stage_vertex_notMem (h : Triangulates (centres w s) tri) (i : Fin N) (l : Fin 3) :
    stage h i (stdSimplex.vertex l) ∉ innerPage n := by
  rcases exists_hexCorner_or_slitEnd (tri i l) with ⟨j, hj⟩ | ⟨k, b, hk⟩
  · exact fun hin => hin.1.ne (by rw [stage_hexCorner h hj.symm]; exact norm_rimCorner n j)
  · intro hin
    have := hin.2 k
    rw [stage_slitEnd h hk.symm] at this
    simp [norm_endOffset] at this

/-! ### The vertices in the manifold -/

variable {Y : Type v'} [TopologicalSpace Y] {y : Y} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat Y y ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, Y)} (P : Presentation φ w t d o g)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h)
  {B : Set M} (hB : B = ∅)

/-- **The number of vertices of the system of an open book.** -/
theorem card_vertexPoints_system :
    (vertexPoints (P.system hh hB)).card = 6 + Fintype.card (Component w × Bool) := by
  classical
  set L := (bookLayering w).withHeights hh
  have hf := P.isBookMap_bookMap
  choose iC lC hC hCn using exists_tri_eq_boundCorner w
  let point : Fin 6 ⊕ (Component w × Bool) → M := fun z =>
    P.quot ((bookSchedule w).tri 0 (iC (classEdge w z)) (stdSimplex.vertex (lC (classEdge w z))),
      ⟨0, le_rfl, zero_le_one⟩)
  have hinj : Injective point := fun z z' e => by
    have hrel := Model.eqvGen_boundary P.quot_eq_iff Model.isFixedIsotopy_snd
      (hCn (classEdge w z)) _ _ _ e
    rw [← boundClass_classEdge w z, ← boundClass_classEdge w z']
    change boundClass w (classEdge w z) = boundClass w (classEdge w z')
    have hx := hC (classEdge w z)
    have hx' := hC (classEdge w z')
    revert hx hx' hrel
    generalize classEdge w z = x
    generalize classEdge w z' = x'
    intro hrel hx hx'
    rcases x with j | ⟨k, b⟩
    · have e := congrArg Subtype.val (eq_of_eqvGen_rim w
        (by rw [hx]; exact norm_rimCorner n j) hrel)
      rw [hx, hx'] at e
      rcases x' with j' | ⟨k', b'⟩
      · rw [rimCorner_injective e.symm]
      · exact absurd ((congrArg (fun c : ℂ => ‖c + 9‖) e).trans (norm_rimCorner n j))
          (norm_slot_add_ne k' (norm_endOffset b'))
    · obtain ⟨a, ha, e⟩ := exists_of_eqvGen_slit w (norm_endOffset b) hx hrel
      rw [hx'] at e
      rcases x' with j' | ⟨k', b'⟩
      · exact absurd ((congrArg (fun c : ℂ => ‖c + 9‖) e).symm.trans (norm_rimCorner n j'))
          (norm_slot_add_ne a (norm_endOffset b))
      · obtain ⟨rfl, hb⟩ := slot_add_inj (norm_endOffset b') (norm_endOffset b) e
        rw [endOffset_injective hb]
        exact congrArg (fun c => Sum.inr (c, b)) ha.symm
  have hset : vertexPoints (P.system hh hB) = Finset.univ.image point := by
    refine Finset.ext fun p => ?_
    rw [mem_vertexPoints, Finset.mem_image]
    constructor
    · rintro ⟨c, a, rfl⟩
      set y := stdSimplex.vertex (S := ℝ) a
      have hzero : ∀ m, L.order c m ≠ a → y (L.order c m) = 0 := fun m hm => by
        simp [y, stdSimplex.vertex, hm]
      have hlow : lowWeight (L.order c) (L.ratios c) y = 0 := by
        rcases eq_or_ne (L.order c 0) a with e | e
        · have : L.order c 2 ≠ a := fun e' =>
            (show (0 : Fin 4) ≠ 2 by decide) ((L.order c).injective (e.trans e'.symm))
          simp [lowWeight, scaled, hzero 2 this]
          exact mul_nonneg (y.2.1 _) (inv_nonneg.2 ((L.ratios c).pos _).le)
        · simp [lowWeight, scaled, hzero 0 e]
          exact mul_nonneg (y.2.1 _) (inv_nonneg.2 ((L.ratios c).pos _).le)
      obtain ⟨β, q, hq⟩ := exists_lowerFace (L.order c) (L.ratios c) y hlow
      obtain ⟨m, rfl⟩ : ∃ m, q = stdSimplex.vertex m := by
        obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (show a ≠ lowerFace (L.order c) β from fun e => by
          have := (stdSimplex.map_succAbove_apply_self _ q).symm.trans
            (DFunLike.congr_fun hq (lowerFace (L.order c) β))
          simp [y, stdSimplex.vertex, e] at this)
        refine ⟨m, stdSimplex.ext (funext fun r => ?_)⟩
        have := DFunLike.congr_fun hq ((lowerFace (L.order c) β).succAbove r)
        refine (stdSimplex.map_succAbove_apply _ q r).symm.trans (this.trans ?_)
        simp [y, stdSimplex.vertex, ← hm, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
      set p := L.quad c (proj (L.order c) (L.ratios c) y)
      have htri : p = (bookSchedule w).tri c (L.pair c β) (stdSimplex.vertex m) :=
        (congrArg (fun z => L.quad c (proj _ _ z)) hq.symm).trans (L.tri_lower c β _).symm
      let hr := bookSchedule w
      set σ := turnover (after (rowTable n) ((bookFlips w).take c) (L.pair c β)).2
      have hst : p = Model.stage (hr.isStage_start c.isLt.le) (L.pair c β)
          (stdSimplex.vertex (σ m)) := by
        refine htri.trans (((hr.isFixedIsotopy_motion c).bijective 1).1 ?_)
        rw [← stdSimplex.map_vertex]
        exact (hr.motion_tri c.isLt.le _ _).trans ((hr.isFixedIsotopy_motion c).fixed 1 _
          (by rw [stdSimplex.map_vertex]; exact stage_vertex_notMem _ _ _)).symm
      have hp : p ∉ innerPage n := hst ▸ stage_vertex_notMem _ _ _
      obtain ⟨x, hx⟩ := exists_boundCorner_eq_stage (hr.isStage_start c.isLt.le) (L.pair c β) (σ m)
      refine ⟨boundClass w x, Finset.mem_univ _, ?_⟩
      have hval : P.quot ((bookSchedule w).tri 0 (iC x) (stdSimplex.vertex (lC x)),
          ⟨0, le_rfl, zero_le_one⟩) = L.cellMap hf c y := by
        show _ = P.bookMap (p, _)
        rw [hf.collapse p hp _ 0, P.bookMap_zero]
        exact congrArg (fun z => P.quot (z, _))
          (Subtype.ext ((hC x).trans (hx.symm.trans (congrArg Subtype.val hst.symm))))
      refine Eq.trans ?_ hval
      rcases x with j | ⟨k, b⟩
      · rfl
      · exact P.quot_slot_eq (Quotient.out_eq _) (norm_endOffset b) (hC _) (hC _)
    · rintro ⟨z, -, rfl⟩
      set i : Fin L.size := iC (classEdge w z)
      set l := lC (classEdge w z)
      obtain ⟨a, ha, -⟩ := L.exists_lower 0 i
      have hface : ∀ q, L.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) = P.rowMap i q := by
        refine congrFun (Continuous.ext_on Layering.dense_pos_simplex
          ((L.cellMap hf a.1).continuous.comp (stdSimplex.continuous_map _))
          (map_continuous _) fun q hq => ?_)
        refine (L.stagePoint_atFace hf (Nat.zero_le _) ha hq).trans ?_
        refine Eq.trans (congrArg (fun s => P.bookMap (L.tri 0 i q, s)) (Subtype.ext ?_))
          (P.bookMap_zero _)
        exact (L.stageHeight_coe (Nat.zero_le _) _).trans (L.height_zero _)
      exact ⟨a.1, a.2.succAbove l, by
        rw [← stdSimplex.map_vertex]
        exact hface _⟩
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin]

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The weights of the vertices of the system of an open book**: `φ⁴` to the number of
components plus three. -/
theorem systemFactor_system {m : ℕ} (ec : Fin m ≃ Component w) :
    systemFactor D (P.system hh hB) = ((D.phi ^ 4 : kˣ) : k) ^ (m + 3) := by
  classical
  have hw : ∀ x : M, pointWeight B x = 2 := fun x => by simp [pointWeight, hB]
  rw [systemFactor, Finset.sum_congr rfl fun x _ => hw x, Finset.sum_const, smul_eq_mul,
    card_vertexPoints_system P hh hB, Fintype.card_prod, Fintype.card_bool,
    ← Fintype.card_congr ec, Fintype.card_fin, ← Units.val_pow_eq_pow_val, ← pow_mul]
  congr 2
  ring

end FieldTheoryResults.Orbifold

end

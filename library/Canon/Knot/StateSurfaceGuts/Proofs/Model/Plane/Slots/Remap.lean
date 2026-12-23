/-
Maps between the complements of graphs that cross the diamonds of the boxes.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Collars
import Canon.Lemmas.Jordan.Arc

/-!
# Graphs across the diamonds

A height `A` over `[-1, 1]` cuts a piece `-A (-p) ≤ q ≤ A p` out of the diamond `|p|, |q| ≤ 1` of a
box.  The state curves with these pieces form a graph.  Stretching each of the two rest pieces of
a diamond linearly in `q` maps the complement of one such graph continuously to that of another
and fixes the points off the diamonds.  The strips of the faces, the middle segments of the bands
and the triangles of the axes are all such pieces.

## Main definitions

* `SkeinStructure.Guts.StripFigure.IsEndHeight`, `SkeinStructure.Guts.StripFigure.middle`.
* `SkeinStructure.StateSurface.BoxSystem.middleGraph`,
  `SkeinStructure.StateSurface.BoxSystem.remap`.
* `SkeinStructure.StateSurface.BoxSystem.stripTop`: the height of the strips.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.faceGraph_eq`
* `SkeinStructure.StateSurface.BoxSystem.mem_connectedComponentIn_middleGraph`
-/

open Set Filter Topology

noncomputable section

namespace SkeinStructure.Guts.StripFigure

/-- A height that stays inside the diamond and cuts a piece symmetric under the half turn. -/
structure IsEndHeight (A : ℝ → ℝ) : Prop where
  continuous : Continuous A
  mem : ∀ p ∈ Ioo (-1 : ℝ) 1, A p ∈ Ioo (-1 : ℝ) 1
  neg_le : ∀ p, -A (-p) ≤ A p

/-- The closed diamond in the coordinates `(p, q)`. -/
def diamond : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

/-- The piece that a height cuts out of the diamond. -/
def middle (A : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {P | P ∈ diamond ∧ P.2 ≤ A P.1 ∧ -A (-P.1) ≤ P.2}

/-- The linear stretch of the part above the height `A` onto the part above `B`. -/
def lift (A B : ℝ → ℝ) (P : ℝ × ℝ) : ℝ :=
  B P.1 + (P.2 - A P.1) * ((1 - B P.1) / (1 - A P.1))

/-- The stretch of both parts. -/
def stretch (A B : ℝ → ℝ) (P : ℝ × ℝ) : ℝ × ℝ :=
  if A P.1 < P.2 then (P.1, lift A B P) else (P.1, -lift A B (-P))

variable {A B : ℝ → ℝ}

/-- Outside the middle a point is over the height or under its half turn. -/
theorem lt_or_lt_of_notMem {P : ℝ × ℝ} (hP : P ∈ diamond) (h : P ∉ middle A) :
    A P.1 < P.2 ∨ A (-P.1) < -P.2 := by
  by_contra hn
  rw [not_or, not_lt, not_lt] at hn
  exact h ⟨hP, hn.1, by linarith [hn.2]⟩

/-- The stretch of the part above the height lies above the height. -/
theorem lift_mem (hA : IsEndHeight A) (hB : IsEndHeight B) {P : ℝ × ℝ}
    (hp : P.1 ∈ Ioo (-1 : ℝ) 1) (h : A P.1 < P.2) (hq : P.2 ≤ 1) :
    B P.1 < lift A B P ∧ lift A B P ≤ 1 := by
  have a1 := (hA.mem _ hp).2
  have b1 := (hB.mem _ hp).2
  have hk : 0 < (1 - B P.1) / (1 - A P.1) := div_pos (by linarith) (by linarith)
  refine ⟨lt_add_of_pos_right _ (mul_pos (by linarith) hk), ?_⟩
  calc lift A B P ≤ B P.1 + (1 - A P.1) * ((1 - B P.1) / (1 - A P.1)) := by
        unfold lift; gcongr
    _ = 1 := by rw [mul_div_cancel₀ _ (by linarith : (1 : ℝ) - A P.1 ≠ 0)]; ring

/-- The stretch fixes the top. -/
theorem lift_one (hA : IsEndHeight A) {p : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 1) :
    lift A B (p, 1) = 1 := by
  have a1 := (hA.mem p hp).2
  simp only [lift]
  rw [mul_div_cancel₀ _ (by linarith : (1 : ℝ) - A p ≠ 0)]
  ring

/-- The stretch maps the complement of one middle to that of the other. -/
theorem stretch_mem (hA : IsEndHeight A) (hB : IsEndHeight B) {P : ℝ × ℝ} (hP : P ∈ diamond)
    (hp : P.1 ∈ Ioo (-1 : ℝ) 1) (h : P ∉ middle A) :
    stretch A B P ∈ diamond ∧ stretch A B P ∉ middle B ∧ (stretch A B P).1 = P.1 := by
  have hb := (hB.mem _ hp).1
  by_cases hq : A P.1 < P.2
  · obtain ⟨h1, h2⟩ := lift_mem hA hB hp hq hP.2.2
    rw [stretch, if_pos hq]
    exact ⟨⟨hP.1, by linarith, h2⟩, fun hm => (hm.2.1).not_gt h1, rfl⟩
  · have hq' := (lt_or_lt_of_notMem hP h).resolve_left hq
    have hp' : -P.1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    obtain ⟨h1, h2⟩ := lift_mem hA hB (P := -P) hp' hq' (by simpa using neg_le.1 hP.2.1)
    rw [stretch, if_neg hq]
    have hb' := (hB.mem _ hp').1
    exact ⟨⟨hP.1, by linarith, by linarith [show B (-P.1) < lift A B (-P) from h1]⟩,
      fun hm => hm.2.2.not_gt (by linarith [show B (-P.1) < lift A B (-P) from h1]), rfl⟩

/-- On the top and the bottom nothing moves. -/
theorem stretch_eq_self (hA : IsEndHeight A) {P : ℝ × ℝ} (hp : P.1 ∈ Ioo (-1 : ℝ) 1)
    (hq : P.2 = 1 ∨ P.2 = -1) : stretch A B P = P := by
  have a := hA.mem _ hp
  have hp' : -P.1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  obtain ⟨p, q⟩ := P
  simp only at a hp hp' hq ⊢
  rcases hq with rfl | rfl
  · rw [stretch, if_pos (by simpa using a.2)]
    simp only [lift_one hA hp]
  · rw [stretch, if_neg (by simpa using a.1.le.trans (le_refl _))]
    simp only [Prod.neg_mk, neg_neg, lift_one hA hp']

/-- The domain of the stretch. -/
theorem continuousOn_stretch (hA : IsEndHeight A) (hB : IsEndHeight B) :
    ContinuousOn (stretch A B) {P | P ∈ diamond ∧ P.1 ∈ Ioo (-1 : ℝ) 1 ∧ P ∉ middle A} := by
  rintro P ⟨hP, hp, hm⟩
  have a := hA.mem _ hp
  have a' := hA.mem _ (show -P.1 ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [hp.2], by linarith [hp.1]⟩)
  have hA' := hA.continuous
  have hB' := hB.continuous
  have h1 : ContinuousAt (lift A B) P := by
    unfold lift
    fun_prop (disch := linarith [a.2])
  have h2 : ContinuousAt (fun Q => lift A B (-Q)) P := by
    unfold lift
    simp only [Prod.fst_neg, Prod.snd_neg]
    fun_prop (disch := linarith [a'.2])
  by_cases hq : A P.1 < P.2
  · refine ((continuous_fst.continuousAt.prodMk h1).continuousWithinAt).congr_of_eventuallyEq ?_
      (if_pos hq)
    filter_upwards [nhdsWithin_le_nhds ((isOpen_lt (hA'.comp continuous_fst)
      continuous_snd).mem_nhds hq)] with Q hQ
    exact if_pos hQ
  · have hq' := (lt_or_lt_of_notMem hP hm).resolve_left hq
    refine ((continuous_fst.continuousAt.prodMk h2.neg).continuousWithinAt).congr_of_eventuallyEq
      ?_ (if_neg hq)
    filter_upwards [nhdsWithin_le_nhds ((isOpen_lt (hA'.comp (continuous_neg.comp continuous_fst))
      continuous_snd.neg).mem_nhds hq')] with Q hQ
    refine if_neg fun h => ?_
    have := hA.neg_le Q.1
    linarith [show A (-Q.1) < -Q.2 from hQ]

/-- The zero height cuts a segment out of the diamond. -/
theorem isEndHeight_zero : IsEndHeight fun _ => 0 where
  continuous := continuous_const
  mem _ _ := by norm_num
  neg_le _ := by simp

/-- The height of the triangles of the axes. -/
theorem isEndHeight_abs : IsEndHeight fun p => |p| where
  continuous := continuous_abs
  mem _ hp := ⟨(neg_lt_zero.2 one_pos).trans_le (abs_nonneg _), abs_lt.2 hp⟩
  neg_le p := by linarith [abs_nonneg p, abs_nonneg (-p)]

end SkeinStructure.Guts.StripFigure

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf
  SkeinStructure.Guts.StripFigure

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The diamond in the coordinates of a box lies in the chart. -/
theorem boxPlane_mem_wide (x : D.crossings) {P : ℝ × ℝ} (hP : |P.1| ≤ 2 ∧ |P.2| ≤ 2) :
    X.boxPlane x P ∈ X.box x '' wide := by
  obtain ⟨a1, a2⟩ := abs_le.1 hP.1
  obtain ⟨b1, b2⟩ := abs_le.1 hP.2
  exact ⟨_, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩

/-- The diamonds of two crossings are apart. -/
theorem eq_of_boxPlane_eq {x y : D.crossings} {P Q : ℝ × ℝ} (hP : |P.1| ≤ 2 ∧ |P.2| ≤ 2)
    (hQ : |Q.1| ≤ 2 ∧ |Q.2| ≤ 2) (e : X.boxPlane x P = X.boxPlane y Q) : x = y ∧ P = Q := by
  obtain rfl : x = y := by
    by_contra hne
    exact disjoint_left.1 (X.disjoint_box hne) (X.boxPlane_mem_wide x hP)
      (e ▸ X.boxPlane_mem_wide y hQ)
  exact ⟨rfl, X.injOn_boxPlane x hP hQ e⟩

/-- A point of the diamond in the chart. -/
theorem abs_le_two_of_mem_diamond {P : ℝ × ℝ} (hP : P ∈ diamond) : |P.1| ≤ 2 ∧ |P.2| ≤ 2 :=
  ⟨(abs_le.2 hP.1).trans one_le_two, (abs_le.2 hP.2).trans one_le_two⟩

/-- Inside a chart a state curve with `|p| ≤ 1`, or in the square of the box, has `|p| = 1`. -/
theorem abs_eq_one_of_mem_stateCurves (x : D.crossings) {P : ℝ × ℝ}
    (hu : |(P.1 + P.2) / 2| < 2 ∧ |(P.2 - P.1) / 2| < 2)
    (h : X.boxPlane x P ∈ X.stateCurves) (hp : |P.1| ≤ 1 ∨ |P.1| + |P.2| ≤ 2) : |P.1| = 1 := by
  have hu' : ((P.1 + P.2) / 2, (P.2 - P.1) / 2) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 :=
    ⟨abs_lt.1 hu.1, abs_lt.1 hu.2⟩
  have key : ∀ σ, (σ = 1 ∨ σ = -1) → ∀ τ ∈ Ioo (-1 : ℝ) 2,
      X.box x (cornerPath σ τ) = X.boxPlane x P → |P.1| = 1 := by
    intro σ hσ τ hτ e
    have e' := X.injOn_box x (cornerPath_mem_wide hσ (Ioo_subset_Icc_self hτ))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hu') e
    simp only [cornerPath, Prod.mk.injEq] at e'
    have h1 := le_abs_self P.1
    have h2 := neg_le_abs P.1
    have h3 := le_abs_self P.2
    have h4 := neg_le_abs P.2
    refine (abs_eq zero_le_one).2 ?_
    rcases le_total τ 0 with a | a <;> rcases le_total τ 1 with b | b <;>
      simp only [max_eq_left, max_eq_right, a, b, sub_nonneg, sub_nonpos] at e' <;>
      rcases hp with hp | hp <;> rcases hσ with rfl | rfl <;>
      first
        | exact .inl (by linarith [e'.1, e'.2])
        | exact .inr (by linarith [e'.1, e'.2])
  rcases X.stateCurves_subset x h with (⟨τ, hτ, e⟩ | ⟨τ, hτ, e⟩) | ho
  · exact key 1 (.inl rfl) τ hτ e
  · exact key (-1) (.inr rfl) τ hτ e
  · exact absurd ho (X.disjoint_otherPart hu')

/-- The state curves with the middles of a height. -/
def middleGraph (A : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  X.stateCurves ∪ ⋃ x, X.boxPlane x '' middle A

open Classical in
/-- The stretch in all the diamonds. -/
def remap (A B : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if h : ∃ x, z ∈ X.boxPlane x '' diamond then
    X.boxPlane h.choose (stretch A B (Function.invFunOn (X.boxPlane h.choose) diamond z))
  else z

variable {A B : ℝ → ℝ}

/-- In a diamond the map is the stretch. -/
theorem remap_boxPlane (x : D.crossings) {P : ℝ × ℝ} (hP : P ∈ diamond) :
    X.remap A B (X.boxPlane x P) = X.boxPlane x (stretch A B P) := by
  have h : ∃ y, X.boxPlane x P ∈ X.boxPlane y '' diamond := ⟨x, P, hP, rfl⟩
  obtain ⟨Q, hQ, e⟩ := h.choose_spec
  obtain ⟨hx, -⟩ := X.eq_of_boxPlane_eq (abs_le_two_of_mem_diamond hQ)
    (abs_le_two_of_mem_diamond hP) e
  rw [remap, dif_pos h, hx, ((X.injOn_boxPlane x).mono fun Q => abs_le_two_of_mem_diamond
    ).leftInvOn_invFunOn hP]

/-- Off the diamonds nothing moves. -/
theorem remap_of_notMem {z : EuclideanSpace ℝ (Fin 2)} (h : ∀ x, z ∉ X.boxPlane x '' diamond) :
    X.remap A B z = z :=
  dif_neg fun ⟨x, hx⟩ => h x hx

/-- Off a middle graph a diamond has only points with `|p| < 1`, outside the middle. -/
theorem mem_of_notMem_middleGraph (x : D.crossings) {P : ℝ × ℝ} (hP : P ∈ diamond)
    (h : X.boxPlane x P ∉ X.middleGraph A) : P.1 ∈ Ioo (-1 : ℝ) 1 ∧ P ∉ middle A := by
  refine ⟨abs_lt.1 (lt_of_le_of_ne (abs_le.2 hP.1) fun e => h (.inl ?_)),
    fun hm => h (.inr (mem_iUnion.2 ⟨x, P, hm, rfl⟩))⟩
  exact X.boxPlane_mem_stateCurves x e (abs_le.2 hP.2)

/-- A point of a chart is off a middle graph outside the middle and off the state curves. -/
theorem boxPlane_notMem_middleGraph (x : D.crossings) {P : ℝ × ℝ} (hP : |P.1| ≤ 2 ∧ |P.2| ≤ 2)
    (hm : P ∉ middle A) (hs : X.boxPlane x P ∉ X.stateCurves) :
    X.boxPlane x P ∉ X.middleGraph A := by
  rintro (h | h)
  · exact hs h
  · obtain ⟨y, Q, hQ, e⟩ := mem_iUnion.1 h
    obtain ⟨rfl, rfl⟩ := X.eq_of_boxPlane_eq (abs_le_two_of_mem_diamond hQ.1) hP e
    exact hm hQ

/-- The map leads from one complement to the other. -/
theorem mapsTo_remap (hA : IsEndHeight A) (hB : IsEndHeight B) :
    MapsTo (X.remap A B) (X.middleGraph A)ᶜ (X.middleGraph B)ᶜ := by
  intro z hz
  by_cases h : ∃ x, z ∈ X.boxPlane x '' diamond
  · obtain ⟨x, P, hP, rfl⟩ := h
    obtain ⟨hp, hm⟩ := X.mem_of_notMem_middleGraph x hP hz
    obtain ⟨h1, h2, h3⟩ := stretch_mem hA hB hP hp hm
    rw [X.remap_boxPlane x hP]
    refine X.boxPlane_notMem_middleGraph x (abs_le_two_of_mem_diamond h1) h2 fun hs => ?_
    obtain ⟨a, b⟩ := abs_le.1 (abs_le.2 h1.2)
    obtain ⟨c, d⟩ := abs_le.1 (abs_le.2 h1.1)
    refine (abs_lt.2 hp).ne
      (h3 ▸ X.abs_eq_one_of_mem_stateCurves x ⟨?_, ?_⟩ hs (.inl (abs_le.2 h1.1)))
      <;> rw [abs_lt] <;> constructor <;> linarith
  · push Not at h
    rw [X.remap_of_notMem h]
    rintro (hs | hs)
    · exact hz (.inl hs)
    · obtain ⟨x, Q, hQ, rfl⟩ := mem_iUnion.1 hs
      exact h x ⟨Q, hQ.1, rfl⟩

/-- The map is continuous off the graph. -/
theorem continuousOn_remap (hA : IsEndHeight A) (hB : IsEndHeight B) :
    ContinuousOn (X.remap A B) (X.middleGraph A)ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  set U := (X.middleGraph A)ᶜ
  have hopen : ∀ x, IsOpen (X.boxPlane x '' (Ioo (-1) 1 ×ˢ Ioo (-1) 1)) := fun x =>
    isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two (by simp) (by simp)
      (isOpen_Ioo.prod isOpen_Ioo) (X.continuous_boxPlane x).continuousOn
      ((X.injOn_boxPlane x).mono fun P hP => abs_le_two_of_mem_diamond
        ⟨Ioo_subset_Icc_self hP.1, Ioo_subset_Icc_self hP.2⟩)
  have hcl : ∀ x, IsCompact (X.boxPlane x '' diamond) := fun x =>
    (isCompact_Icc.prod isCompact_Icc).image (X.continuous_boxPlane x)
  let K : Option D.crossings → Set (EuclideanSpace ℝ (Fin 2)) := fun o =>
    o.elim (⋃ x, X.boxPlane x '' (Ioo (-1) 1 ×ˢ Ioo (-1) 1))ᶜ fun x => X.boxPlane x '' diamond
  refine LocallyFinite.continuous (f := fun o => (Subtype.val ⁻¹' K o : Set U))
    (locallyFinite_of_finite _) ?_ (fun o => IsClosed.preimage continuous_subtype_val ?_) ?_
  · refine eq_univ_of_forall fun q => mem_iUnion.2 ?_
    by_cases h : (q : EuclideanSpace ℝ (Fin 2)) ∈
        ⋃ x, X.boxPlane x '' (Ioo (-1) 1 ×ˢ Ioo (-1) 1)
    · obtain ⟨x, hx⟩ := mem_iUnion.1 h
      exact ⟨some x, image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hx⟩
    · exact ⟨none, h⟩
  · cases o
    exacts [(isOpen_iUnion hopen).isClosed_compl, (hcl _).isClosed]
  intro o
  cases o with
  | none =>
    refine continuous_subtype_val.continuousOn.congr fun q hq => ?_
    by_cases h : ∃ x, (q : EuclideanSpace ℝ (Fin 2)) ∈ X.boxPlane x '' diamond
    · obtain ⟨x, P, hP, e⟩ := h
      show X.remap A B (q : EuclideanSpace ℝ (Fin 2)) = _
      obtain ⟨hp, -⟩ := X.mem_of_notMem_middleGraph x hP (e ▸ q.2)
      rw [← e, X.remap_boxPlane x hP, stretch_eq_self hA hp]
      refine (abs_eq zero_le_one).1 (le_antisymm (abs_le.2 hP.2) (not_lt.1 fun hlt => ?_))
      exact hq (mem_iUnion.2 ⟨x, P, ⟨hp, abs_lt.1 hlt⟩, e⟩)
    · exact X.remap_of_notMem (not_exists.1 h)
  | some x =>
    have hinj : InjOn (X.boxPlane x) diamond :=
      (X.injOn_boxPlane x).mono fun P => abs_le_two_of_mem_diamond
    have hc : ContinuousOn
        (fun z => X.boxPlane x (stretch A B (Function.invFunOn (X.boxPlane x) diamond z)))
        (X.boxPlane x '' diamond ∩ U) := by
      refine (X.continuous_boxPlane x).comp_continuousOn ((continuousOn_stretch hA hB).comp
        ((Jordan.continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc)
          (X.continuous_boxPlane x).continuousOn hinj).mono inter_subset_left) ?_)
      rintro _ ⟨⟨P, hP, rfl⟩, hU⟩
      rw [mem_ofPred, hinj.leftInvOn_invFunOn hP]
      exact ⟨hP, X.mem_of_notMem_middleGraph x hP hU⟩
    refine (hc.comp continuous_subtype_val.continuousOn fun q hq => ⟨hq, q.2⟩).congr ?_
    rintro ⟨_, hqU⟩ ⟨P, hP, rfl⟩
    show X.remap A B (X.boxPlane x P) =
      X.boxPlane x (stretch A B (Function.invFunOn (X.boxPlane x) diamond _))
    rw [X.remap_boxPlane x hP, hinj.leftInvOn_invFunOn hP]

/-- Points off the diamonds joined off one middle graph are joined off every other. -/
theorem mem_connectedComponentIn_middleGraph (hA : IsEndHeight A) (hB : IsEndHeight B)
    {z w : EuclideanSpace ℝ (Fin 2)} (hz : ∀ x, z ∉ X.boxPlane x '' diamond)
    (hw : ∀ x, w ∉ X.boxPlane x '' diamond)
    (h : w ∈ connectedComponentIn (X.middleGraph A)ᶜ z) :
    w ∈ connectedComponentIn (X.middleGraph B)ᶜ z := by
  have hzA : z ∈ (X.middleGraph A)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨w, h⟩
  have hsub := connectedComponentIn_subset (X.middleGraph A)ᶜ z
  refine (isPreconnected_connectedComponentIn.image _
    ((X.continuousOn_remap hA hB).mono hsub)).subset_connectedComponentIn
    ⟨z, mem_connectedComponentIn hzA, X.remap_of_notMem hz⟩ ?_ ⟨w, h, X.remap_of_notMem hw⟩
  exact image_subset_iff.2 fun q hq => X.mapsTo_remap hA hB (hsub hq)

/-- The height of the strips. -/
def stripTop (p : ℝ) : ℝ := stripPos bandProfile (max (-1) (min 1 p)) (3 / 2)

/-- The upper end of a strip turned by a half turn is its lower end. -/
theorem stripPos_neg (p t : ℝ) :
    stripPos bandProfile (-p) (-t) = -stripPos bandProfile p t := by
  have h : tilt (-p) (-t) = -tilt p t := by simp only [tilt]; ring
  simp only [stripPos, h, halfLength, bandProfile, profile_neg, Real.sin_neg, neg_sq]
  ring

/-- Over `[-1, 1]` the height is the end of the strip. -/
theorem stripTop_of_mem {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) :
    stripTop p = stripPos bandProfile p (3 / 2) := by
  rw [stripTop, min_eq_right hp.2, max_eq_right hp.1]

/-- The height stays inside the diamond. -/
theorem stripTop_mem (p : ℝ) : stripTop p ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.1 (abs_stripPos_lt_one isHeight_bandProfile
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ (by norm_num))

/-- The height of the strips cuts the strips out of the diamonds. -/
theorem isEndHeight_stripTop : IsEndHeight stripTop where
  continuous := by
    have h := isHeight_bandProfile.continuous
    unfold stripTop stripPos halfLength tilt
    fun_prop
  mem p _ := stripTop_mem p
  neg_le p := by
    set a := max (-1) (min 1 p)
    have ha : a ∈ Icc (-1 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have e : max (-1) (min 1 (-p)) = -a := by
      simp only [a]
      rcases le_total p (-1) with h | h <;> rcases le_total p 1 with h' | h' <;>
        simp [min_def, max_def] <;> split_ifs <;> linarith
    simp only [stripTop, e]
    rw [← stripPos_neg, neg_neg]
    exact (stripPos_lt isHeight_bandProfile ((abs_le.2 ha).trans (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num)).le

/-- **The graph of the faces** is the middle graph of the height of the strips. -/
theorem faceGraph_eq : X.faceGraph = X.middleGraph stripTop := by
  refine congrArg (X.stateCurves ∪ ·) (iUnion_congr fun x => ?_)
  show X.stripPlane x '' _ = _
  have hmem : ∀ {p : ℝ}, p ∈ Icc (-1 : ℝ) 1 → -stripTop (-p) = stripPos bandProfile p (-(3 / 2)) :=
    fun {p} hp => by
    rw [stripTop_of_mem ⟨by linarith [hp.2], by linarith [hp.1]⟩, ← stripPos_neg, neg_neg]
  have hle : ∀ {p t t' : ℝ}, p ∈ Icc (-1 : ℝ) 1 → |t| ≤ 7 / 2 → |t'| ≤ 7 / 2 → t ≤ t' →
      stripPos bandProfile p t ≤ stripPos bandProfile p t' := fun hp ht ht' h =>
    h.eq_or_lt.elim (fun e => by rw [e]) fun h =>
      (stripPos_lt isHeight_bandProfile ((abs_le.2 hp).trans (by norm_num)) ht ht' h).le
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
    have ht7 : |t| ≤ 7 / 2 := (abs_le.2 ht).trans (by norm_num)
    refine ⟨(p, stripPos bandProfile p t),
      ⟨⟨hp, abs_le.1 (abs_stripPos_lt_one isHeight_bandProfile hp ht7).le⟩, ?_, ?_⟩, rfl⟩
    · rw [stripTop_of_mem hp]
      exact hle hp ht7 (by norm_num) ht.2
    · rw [hmem hp]
      exact hle hp (by norm_num) ht7 ht.1
  · rintro _ ⟨⟨p, q⟩, ⟨⟨hp, -⟩, h1, h2⟩, rfl⟩
    rw [stripTop_of_mem hp] at h1
    rw [hmem hp] at h2
    have hc : Continuous fun t => stripPos bandProfile p t := by
      unfold stripPos tilt
      fun_prop
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by norm_num) hc.continuousOn ⟨h2, h1⟩
    exact ⟨(p, t), ⟨hp, ht⟩, congrArg (fun v => X.boxPlane x (p, v)) e⟩

end SkeinStructure.StateSurface.BoxSystem

end

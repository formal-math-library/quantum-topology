/-
The ends at the fixed corners of an action.
-/
import Canon.Lemmas.CassonGordon.Model.EndGluing
import Canon.Lemmas.CassonGordon.Model.InducedQuotient
import Canon.Lemmas.CassonGordon.Model.PolarBall
import Canon.Lemmas.CassonGordon.Signature.CompactExtension

/-!
# Ends at fixed corners

Let a finite abelian group act on a compact 4-manifold, freely off finitely many fixed corners,
each with a chart in which it acts by one and the same orthogonal representation.  The space
induced from the complement of the corners has one end for each corner, with base the space
induced from the unit sphere.

## Main definitions and results

* `CassonGordon.CornerData`: the action with its corners.
* `CassonGordon.CornerData.cornerEnd`, `CassonGordon.CornerData.isCylinderEnd_cornerEnd`.
-/

open Set Function Topology Metric Manifold AlgebraicTopology Pointwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- An action, free off fixed corners at which it is linear in charts. -/
structure CornerData (Γ P ι : Type) [CommGroup Γ] [TopologicalSpace P] [MulAction Γ P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] where
  /-- The charts at the corners. -/
  chart : ι → OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin 4))
  /-- The charts are smooth. -/
  contMDiffOn_chart : ∀ q, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (chart q) (chart q).source
  /-- Their inverses are smooth. -/
  contMDiffOn_symm : ∀ q, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (chart q).symm (chart q).target
  /-- The representation at the corners. -/
  rot : Γ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
  /-- The corners. -/
  centre : ι → P
  /-- A corner is in its chart. -/
  centre_mem : ∀ q, centre q ∈ (chart q).source
  /-- A corner has coordinate zero. -/
  chart_centre : ∀ q, chart q (centre q) = 0
  /-- The domains of the charts are invariant. -/
  smul_mem : ∀ (h : Γ) (q : ι), ∀ x ∈ (chart q).source, h • x ∈ (chart q).source
  /-- The action in the charts. -/
  chart_smul : ∀ (h : Γ) (q : ι), ∀ x ∈ (chart q).source, chart q (h • x) = rot h (chart q x)
  /-- The domains of the charts are disjoint. -/
  disjoint : Pairwise fun q q' => Disjoint (chart q).source (chart q').source
  /-- A common radius. -/
  radius : ℝ
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The closed balls lie in the charts. -/
  closedBall_subset : ∀ q, closedBall 0 radius ⊆ (chart q).target
  /-- Off the corners the action is free. -/
  free : ∀ (h : Γ) (x : P), x ∉ range centre → h • x = x → h = 1

namespace CornerData

variable {Γ P ι : Type} [CommGroup Γ] [TopologicalSpace P] [T2Space P] [MulAction Γ P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] [Finite ι] (C : CornerData Γ P ι)

omit [T2Space P] [Finite ι] in
/-- The corners are fixed. -/
theorem smul_centre (h : Γ) (q : ι) : h • C.centre q = C.centre q :=
  (C.chart q).injOn (C.smul_mem h q _ (C.centre_mem q)) (C.centre_mem q)
    (by rw [C.chart_smul h q _ (C.centre_mem q), C.chart_centre, map_zero])

/-- The complement of the corners. -/
def puncture : TopologicalSpace.Opens P :=
  ⟨(range C.centre)ᶜ, (finite_range C.centre).isClosed.isOpen_compl⟩

/-- The complement of the corners as a space. -/
abbrev Punctured : Type := ↥C.puncture

instance : MulAction Γ C.Punctured where
  smul h x := ⟨h • (x : P), fun ⟨q, e⟩ => x.2 ⟨q, by
    have h1 : h⁻¹ • C.centre q = (x : P) := by rw [e, inv_smul_smul]
    rwa [C.smul_centre] at h1⟩⟩
  one_smul x := Subtype.ext (one_smul Γ (x : P))
  mul_smul h h' x := Subtype.ext (mul_smul h h' (x : P))

/-- The action on the complement of the corners. -/
theorem coe_smul (h : Γ) (x : C.Punctured) : ((h • x : C.Punctured) : P) = h • (x : P) := rfl

instance : IsCancelSMul Γ C.Punctured where
  right_cancel' h h' x e := by
    have h1 : h • (x : P) = h' • (x : P) := congrArg Subtype.val e
    have h2 : h'⁻¹ * h = 1 := C.free _ _ x.2 (by rw [mul_smul, h1, inv_smul_smul])
    exact (inv_mul_eq_one.1 h2).symm

instance : LocallyCompactSpace C.Punctured :=
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) C.Punctured

instance [ContinuousConstSMul Γ P] : ContinuousConstSMul Γ C.Punctured :=
  ⟨fun h => ((continuous_const_smul h).comp continuous_subtype_val).subtype_mk _⟩

/-- The action on the complement of the corners is smooth. -/
theorem contMDiff_smul_punctured
    (hsm : ∀ h : Γ, ContMDiff (𝓡 4) (𝓡 4) ∞ (h • · : P → P)) (h : Γ) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (h • · : C.Punctured → C.Punctured) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 ((hsm h).comp contMDiff_subtype_val)

omit [T2Space P] [Finite ι] in
/-- A point of the punctured ball is in the target of the chart. -/
theorem mem_target (q : ι) (w : puncturedBall C.radius) :
    (w : EuclideanSpace ℝ (Fin 4)) ∈ (C.chart q).target :=
  C.closedBall_subset q (mem_closedBall_zero_iff.2 (norm_mem_Ioo w).2.le)

/-- The punctured ball at a corner. -/
def coord (q : ι) : C(puncturedBall C.radius, C.Punctured) where
  toFun w := ⟨(C.chart q).symm w, fun ⟨q', e⟩ => by
    have hs := (C.chart q).map_target (C.mem_target q w)
    rw [← e] at hs
    obtain rfl : q' = q := by_contra fun hne =>
      disjoint_left.1 (C.disjoint hne) (C.centre_mem q') hs
    have h1 : C.chart q' (C.centre q') = w := by rw [e, (C.chart q').right_inv (C.mem_target q' w)]
    rw [C.chart_centre] at h1
    exact (mem_puncturedBall.1 w.2).2 h1.symm⟩
  continuous_toFun := ((C.chart q).continuousOn_symm.comp_continuous continuous_subtype_val
    fun w => C.mem_target q w).subtype_mk _

/-- The coordinate of a point of the ball at a corner. -/
theorem chart_coord (q : ι) (w : puncturedBall C.radius) :
    C.chart q (C.coord q w) = (w : EuclideanSpace ℝ (Fin 4)) :=
  (C.chart q).right_inv (C.mem_target q w)

/-- A point of the ball at a corner lies in the chart. -/
theorem coord_mem (q : ι) (w : puncturedBall C.radius) :
    ((C.coord q w : C.Punctured) : P) ∈ (C.chart q).source :=
  (C.chart q).map_target (C.mem_target q w)

/-- The balls at the corners are embedded and disjoint. -/
theorem coord_eq_coord_iff {q q' : ι} {w w' : puncturedBall C.radius} :
    C.coord q w = C.coord q' w' ↔ q = q' ∧ w = w' := by
  refine ⟨fun e => ?_, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  obtain rfl : q = q' := by_contra fun hne =>
    disjoint_left.1 (C.disjoint hne) (C.coord_mem q w) (e ▸ C.coord_mem q' w')
  exact ⟨rfl, Subtype.ext (by rw [← C.chart_coord q w, e, C.chart_coord])⟩

/-- The ball at a corner is openly embedded. -/
theorem isOpenEmbedding_coord (q : ι) : IsOpenEmbedding (C.coord q) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (C.coord q).continuous
    (fun w w' e => (C.coord_eq_coord_iff.1 e).2) fun S hS => ?_
  refine isOpen_induced_iff.2 ⟨_, (C.chart q).isOpen_image_symm_of_subset_target
    ((puncturedBall C.radius).isOpen.isOpenMap_subtype_val S hS)
    (by rintro _ ⟨w, -, rfl⟩; exact C.mem_target q w), ?_⟩
  ext x
  exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, e⟩ => ⟨w, hw, Subtype.ext e⟩,
    fun ⟨w, hw, e⟩ => ⟨_, ⟨w, hw, rfl⟩, congrArg Subtype.val e⟩⟩

/-- The action on the ball at a corner. -/
theorem coord_smul (h : Γ) (q : ι) {w w' : puncturedBall C.radius}
    (e : (w' : EuclideanSpace ℝ (Fin 4)) = C.rot h w) : C.coord q w' = h • C.coord q w := by
  refine Subtype.ext ((C.chart q).injOn (C.coord_mem q w')
    (C.smul_mem h q _ (C.coord_mem q w)) ?_)
  rw [C.chart_coord, C.coe_smul, C.chart_smul h q _ (C.coord_mem q w), C.chart_coord, e]

/-- The ball at a corner is smooth. -/
theorem contMDiff_coord (q : ι) : ContMDiff (𝓡 4) (𝓡 4) ∞ (C.coord q) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1
    ((C.contMDiffOn_symm q).comp_contMDiff contMDiff_subtype_val (C.mem_target q))

section End

variable {G : Type} [CommGroup G] (φ : Γ →* G)

/-- The bases of the ends. -/
abbrev EndBase (R : Γ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) : Type :=
  InducedQuotient φ (RotSphere R)

/-- The point of the cylinder at a corner in the copies. -/
def endLift (q : ι) (p : Induced φ (RotSphere C.rot) × ℝ) : Induced φ C.Punctured :=
  Induced.mk φ (Induced.index p.1)
    (C.coord q (polarBall C.radius_pos (Induced.proj p.1, -p.2)))

/-- The cylinder at a corner. -/
def cornerCylinder (q : ι) (p : EndBase φ C.rot × ℝ) : InducedQuotient φ C.Punctured :=
  Quotient.lift (fun z => inducedProj φ (C.endLift φ q (z, p.2))) (fun z z' hz => by
    obtain ⟨h, rfl⟩ : ∃ h : Γ, h • z' = z := hz
    refine Quotient.eq''.2 ⟨h, ?_⟩
    show h • Induced.mk φ _ _ = Induced.mk φ _ _
    rw [Induced.smul_mk, ← C.coord_smul h q (polarBall_smul C.radius_pos h _ _)]
    rfl) p.1

/-- The ends at the corners. -/
def cornerEnd (p : Sheets ι (EndBase φ C.rot) × ℝ) : InducedQuotient φ C.Punctured :=
  C.cornerCylinder φ (Sheets.index p.1) (Sheets.proj p.1, p.2)

/-- The ends on a class. -/
theorem cornerEnd_class (q : ι) (g : G) (u : RotSphere C.rot) (t : ℝ) :
    C.cornerEnd φ (Sheets.mk q (inducedClass φ g u), t) =
      inducedClass φ g (C.coord q (polarBall C.radius_pos (u, -t))) := rfl

omit [T2Space P] [Finite ι] in
/-- Every point of the ends is the image of a class. -/
theorem exists_eq_class (l : Sheets ι (EndBase φ C.rot)) :
    ∃ q g u, Sheets.mk q (inducedClass φ g u) = l := by
  obtain ⟨g, u, e⟩ := exists_inducedClass_eq (Sheets.proj l)
  exact ⟨Sheets.index l, g, u, by rw [e, Sheets.mk_index_proj]⟩

/-- The ends commute with `G`. -/
theorem cornerEnd_smul (a : G) (q : ι) (l : EndBase φ C.rot) (t : ℝ) :
    C.cornerEnd φ (Sheets.mk q (a • l), t) = a • C.cornerEnd φ (Sheets.mk q l, t) := by
  obtain ⟨g, u, rfl⟩ := exists_inducedClass_eq l
  rfl

/-- The ends are injective. -/
theorem injective_cornerEnd : Injective (C.cornerEnd φ) := by
  rintro ⟨l, t⟩ ⟨l', t'⟩ e
  obtain ⟨q, g, u, rfl⟩ := C.exists_eq_class φ l
  obtain ⟨q', g', u', rfl⟩ := C.exists_eq_class φ l'
  rw [cornerEnd_class, cornerEnd_class] at e
  obtain ⟨h, h1, h2⟩ := inducedClass_eq_iff.1 e
  rw [← C.coord_smul h q' (polarBall_smul C.radius_pos h u' (-t'))] at h2
  obtain ⟨rfl, h3⟩ := C.coord_eq_coord_iff.1 h2
  have h4 := (polarBall (R := C.rot) C.radius_pos).injective h3
  obtain ⟨rfl, h5⟩ := Prod.ext_iff.1 h4.symm
  obtain rfl : t = t' := neg_injective h5
  exact Prod.ext (congrArg (Sheets.mk q') (inducedClass_eq_iff.2 ⟨h, h1, rfl⟩)) rfl

variable [ContinuousConstSMul Γ P]

/-- The cylinder at a corner is continuous and open. -/
theorem continuous_isOpenMap_cornerCylinder (q : ι) :
    Continuous (C.cornerCylinder φ q) ∧ IsOpenMap (C.cornerCylinder φ q) := by
  have hq : IsOpenQuotientMap (Prod.map (inducedProj φ) id :
      Induced φ (RotSphere C.rot) × ℝ → EndBase φ C.rot × ℝ) :=
    MulAction.isOpenQuotientMap_quotientMk.prodMap IsOpenQuotientMap.id
  have hcomp : C.cornerCylinder φ q ∘ Prod.map (inducedProj φ) id =
      inducedProj φ ∘ C.endLift φ q := rfl
  let f : C(RotSphere C.rot × ℝ, C.Punctured) :=
    ⟨fun p => C.coord q (polarBall C.radius_pos (p.1, -p.2)), (C.coord q).continuous.comp
      ((polarBall C.radius_pos).continuous.comp (continuous_fst.prodMk continuous_snd.neg))⟩
  have hf : IsOpenMap f := (C.isOpenEmbedding_coord q).isOpenMap.comp
    ((polarBall C.radius_pos).isOpenMap.comp
      (IsOpenMap.id.prodMap (Homeomorph.neg ℝ).isOpenMap))
  have hsheet : ∀ g : G, IsOpenEmbedding
      (Prod.map (Induced.mk φ g) id : RotSphere C.rot × ℝ → Induced φ (RotSphere C.rot) × ℝ) :=
    fun g => (Induced.isOpenEmbedding_mk g).prodMap IsOpenEmbedding.id
  constructor
  · refine hq.isQuotientMap.continuous_iff.2 ?_
    rw [hcomp]
    refine continuous_quotient_mk'.comp (continuous_iff_continuousAt.2 fun ⟨z, t⟩ => ?_)
    refine ((hsheet (Induced.index z)).continuousAt_iff
      (x := ((Induced.proj z, t) : RotSphere C.rot × ℝ))).1 ?_
    exact ((Induced.isOpenEmbedding_mk _).continuous.comp f.continuous).continuousAt
  · intro S hS
    have hpre : IsOpen (Prod.map (inducedProj φ) id ⁻¹' S) := hS.preimage hq.continuous
    have himg : C.cornerCylinder φ q '' S =
        inducedProj φ '' ⋃ g : G, Induced.mk φ g ''
          (f '' (Prod.map (Induced.mk φ g) id ⁻¹' (Prod.map (inducedProj φ) id ⁻¹' S))) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨⟨z, t⟩, rfl⟩ := hq.surjective p
        exact ⟨_, mem_iUnion.2 ⟨Induced.index z, _, ⟨(Induced.proj z, t), hp, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, hz, rfl⟩
        obtain ⟨g, _, ⟨⟨u, t⟩, hp, rfl⟩, rfl⟩ := mem_iUnion.1 hz
        exact ⟨_, hp, rfl⟩
    rw [himg]
    exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ (isOpen_iUnion fun g =>
      (Induced.isOpenEmbedding_mk g).isOpenMap _ (hf _ (hpre.preimage (hsheet g).continuous)))

/-- The ends are openly embedded. -/
theorem isOpenEmbedding_cornerEnd : IsOpenEmbedding (C.cornerEnd φ) := by
  have hs : ∀ q : ι, IsOpenEmbedding (Prod.map (Sheets.mk q) id :
      EndBase φ C.rot × ℝ → Sheets ι (EndBase φ C.rot) × ℝ) :=
    fun q => (Sheets.isOpenEmbedding_mk q).prodMap IsOpenEmbedding.id
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun ⟨l, t⟩ => ?_) (C.injective_cornerEnd φ) fun S hS => ?_
  · refine ((hs (Sheets.index l)).continuousAt_iff
      (x := ((Sheets.proj l, t) : EndBase φ C.rot × ℝ))).1 ?_
    exact (C.continuous_isOpenMap_cornerCylinder φ _).1.continuousAt
  · have himg : C.cornerEnd φ '' S =
        ⋃ q, C.cornerCylinder φ q '' (Prod.map (Sheets.mk q) id ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨⟨l, t⟩, hp, rfl⟩
        exact mem_iUnion.2 ⟨Sheets.index l, (Sheets.proj l, t), hp, rfl⟩
      · intro hy
        obtain ⟨q, ⟨l, t⟩, hp, rfl⟩ := mem_iUnion.1 hy
        exact ⟨_, hp, rfl⟩
    rw [himg]
    exact isOpen_iUnion fun q =>
      (C.continuous_isOpenMap_cornerCylinder φ q).2 _ (hS.preimage (hs q).continuous)

/-- The points of `P` in the shells at the corners at times in `s`. -/
def shell (s : Set ℝ) : Set P :=
  ⋃ q, (C.chart q).symm '' {w | ∃ t ∈ s, ‖w‖ = radiusAt C.radius (-t)}

omit [ContinuousConstSMul Γ P] in
/-- **The ends at times in `s`.** -/
theorem class_mem_cornerEnd_iff (g : G) (x : C.Punctured) (s : Set ℝ) :
    inducedClass φ g x ∈ C.cornerEnd φ '' (univ ×ˢ s) ↔ (x : P) ∈ C.shell s := by
  constructor
  · rintro ⟨⟨l, t⟩, ⟨-, ht⟩, e⟩
    obtain ⟨q, g', u, rfl⟩ := C.exists_eq_class φ l
    rw [cornerEnd_class] at e
    obtain ⟨h, -, h2⟩ := inducedClass_eq_iff.1 e.symm
    rw [← C.coord_smul h q (polarBall_smul C.radius_pos h u (-t))] at h2
    exact mem_iUnion.2 ⟨q, _, ⟨t, ht, norm_polarBall C.radius_pos (h • u, -t)⟩,
      congrArg Subtype.val h2⟩
  · intro hx
    obtain ⟨q, w, ⟨t, ht, hw⟩, hwx⟩ := mem_iUnion.1 hx
    have h := radiusAt_mem_Ioo C.radius_pos (-t)
    have hwm : w ∈ puncturedBall C.radius :=
      mem_puncturedBall.2 ⟨hw.trans_lt h.2, norm_pos_iff.1 (hw ▸ h.1)⟩
    obtain ⟨⟨u, t'⟩, he⟩ := (polarBall (R := C.rot) C.radius_pos).surjective ⟨w, hwm⟩
    obtain rfl : t' = -t := (strictMono_radiusAt C.radius_pos).injective <| by
      rw [← hw, ← norm_polarBall C.radius_pos (u, t'), he]
    refine ⟨(Sheets.mk q (inducedClass φ g u), t), ⟨trivial, ht⟩, ?_⟩
    rw [cornerEnd_class, he]
    exact congrArg (inducedClass φ g) (Subtype.ext hwx)

omit [T2Space P] [Finite ι] [ContinuousConstSMul Γ P] in
/-- The shells of the times after `t` fill the balls. -/
theorem shell_Ioi_subset (t : ℝ) {x : P} (hx : x ∉ range C.centre)
    (h : x ∈ ⋃ q, (C.chart q).symm '' ball 0 (radiusAt C.radius (-t))) :
    x ∈ C.shell (Ioi t) := by
  obtain ⟨q, w, hw, rfl⟩ := mem_iUnion.1 h
  have hw' : ‖w‖ < radiusAt C.radius (-t) := mem_ball_zero_iff.1 hw
  have hr := radiusAt_mem_Ioo C.radius_pos (-t)
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 fun e => hx ⟨q, by
    rw [e, ← C.chart_centre q, (C.chart q).left_inv (C.centre_mem q)]⟩
  have hlog := radiusAt_log (r := C.radius) (ρ := ‖w‖) ⟨h0, hw'.trans hr.2⟩
  rw [← hlog] at hw'
  refine mem_iUnion.2 ⟨q, w, ⟨-Real.log (‖w‖ / (C.radius - ‖w‖)), ?_, ?_⟩, rfl⟩
  · have := (strictMono_radiusAt C.radius_pos).lt_iff_lt.1 hw'
    exact lt_neg_of_lt_neg this
  · rw [neg_neg, hlog]

variable [CompactSpace P] [Finite G]

omit [T2Space P] [Finite ι] [ContinuousConstSMul Γ P] [CompactSpace P] [Finite G] in
/-- The shells of the times from `t` on are the closed balls without their centres. -/
theorem mem_shell_Ici_iff (t : ℝ) {x : P} (hx : x ∉ range C.centre) :
    x ∈ C.shell (Ici t) ↔
      x ∈ ⋃ q, (C.chart q).symm '' closedBall 0 (radiusAt C.radius (-t)) := by
  constructor
  · intro hz
    obtain ⟨q, w, ⟨s, hs, hw⟩, e⟩ := mem_iUnion.1 hz
    refine mem_iUnion.2 ⟨q, w, mem_closedBall_zero_iff.2 (hw.trans_le ?_), e⟩
    exact (strictMono_radiusAt C.radius_pos).monotone (neg_le_neg hs)
  · intro hz
    obtain ⟨q, w, hw, e⟩ := mem_iUnion.1 hz
    have hw' := mem_closedBall_zero_iff.1 hw
    rcases hw'.eq_or_lt with h | h
    · exact mem_iUnion.2 ⟨q, w, ⟨t, le_refl t, h⟩, e⟩
    · obtain ⟨q', w', ⟨s, hs, hw''⟩, e'⟩ := mem_iUnion.1 (C.shell_Ioi_subset t hx
        (mem_iUnion.2 ⟨q, w, mem_ball_zero_iff.2 h, e⟩))
      exact mem_iUnion.2 ⟨q', w', ⟨s, (show s ∈ Ici t from (show t < s from hs).le), hw''⟩, e'⟩

omit [Finite G] [CompactSpace P] in
/-- The tails are closed. -/
theorem isClosed_tail_cornerEnd (t : ℝ) :
    IsClosed (C.cornerEnd φ '' (univ ×ˢ Ici t)) := by
  rw [← MulAction.isOpenQuotientMap_quotientMk.isQuotientMap.isClosed_preimage]
  have e : Quotient.mk _ ⁻¹' (C.cornerEnd φ '' (univ ×ˢ Ici t)) =
      (fun z : Induced φ C.Punctured => ((Induced.proj z : C.Punctured) : P)) ⁻¹'
        ⋃ q, (C.chart q).symm '' closedBall 0 (radiusAt C.radius (-t)) := by
    ext z
    show inducedClass φ (Induced.index z) (Induced.proj z) ∈ C.cornerEnd φ '' (univ ×ˢ Ici t) ↔ _
    rw [C.class_mem_cornerEnd_iff, C.mem_shell_Ici_iff t (Induced.proj z).2]
    rfl
  rw [e]
  refine IsClosed.preimage (continuous_subtype_val.comp Induced.continuous_proj)
    (isClosed_iUnion_of_finite fun q => ?_)
  exact ((isCompact_closedBall 0 _).image_of_continuousOn ((C.chart q).continuousOn_symm.mono
    ((closedBall_subset_closedBall (radiusAt_mem_Ioo C.radius_pos (-t)).2.le).trans
      (C.closedBall_subset q)))).isClosed

omit [ContinuousConstSMul Γ P] in
/-- Off an open tail the space is compact. -/
theorem isCompact_core_cornerEnd (t : ℝ) :
    IsCompact (C.cornerEnd φ '' (univ ×ˢ Ioi t))ᶜ := by
  let B := ⋃ q, (C.chart q).symm '' ball 0 (radiusAt C.radius (-t))
  have hB : IsOpen B := isOpen_iUnion fun q => (C.chart q).isOpen_image_symm_of_subset_target
    isOpen_ball ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall (radiusAt_mem_Ioo C.radius_pos (-t)).2.le)).trans
        (C.closedBall_subset q))
  have hK : IsCompact (Subtype.val ⁻¹' Bᶜ : Set C.Punctured) := by
    refine Subtype.isCompact_iff.2 ?_
    rw [image_preimage_eq_of_subset]
    · exact hB.isClosed_compl.isCompact
    · intro x hx
      rw [Subtype.range_coe]
      rintro ⟨q, rfl⟩
      refine hx (mem_iUnion.2 ⟨q, 0, mem_ball_self (radiusAt_mem_Ioo C.radius_pos (-t)).1, ?_⟩)
      rw [← C.chart_centre q, (C.chart q).left_inv (C.centre_mem q)]
  have himg : (C.cornerEnd φ '' (univ ×ˢ Ioi t))ᶜ =
      ⋃ g : G, inducedClass φ g '' (Subtype.val ⁻¹' Bᶜ) := by
    ext y
    obtain ⟨g, x, rfl⟩ := exists_inducedClass_eq y
    rw [mem_compl_iff, C.class_mem_cornerEnd_iff, mem_iUnion]
    constructor
    · exact fun hx => ⟨g, x, fun hxB => hx (C.shell_Ioi_subset t x.2 hxB), rfl⟩
    · rintro ⟨g', x', hx', e⟩ hx
      have hs := (C.class_mem_cornerEnd_iff φ g x (Ioi t)).2 hx
      rw [← e, C.class_mem_cornerEnd_iff] at hs
      obtain ⟨q, w, ⟨s, hs', hw⟩, e'⟩ := mem_iUnion.1 hs
      refine hx' (mem_iUnion.2 ⟨q, w, mem_ball_zero_iff.2 (hw.trans_lt ?_), e'⟩)
      exact strictMono_radiusAt C.radius_pos (neg_lt_neg hs')
  rw [himg]
  exact isCompact_iUnion fun g => hK.image (inducedClass φ g).continuous

/-- **The corners give ends.** -/
theorem isCylinderEnd_cornerEnd : IsCylinderEnd (C.cornerEnd φ) :=
  ⟨C.isOpenEmbedding_cornerEnd φ, C.isClosed_tail_cornerEnd φ, C.isCompact_core_cornerEnd φ⟩

end End

/-- The complement of the closed balls at the corners before the middle level. -/
def core : Set P :=
  (⋃ q, (C.chart q).symm '' closedBall 0 (radiusAt C.radius 0))ᶜ

/-- The core is open. -/
theorem isOpen_core : IsOpen C.core :=
  (isClosed_iUnion_of_finite fun q => ((isCompact_closedBall 0 _).image_of_continuousOn
    ((C.chart q).continuousOn_symm.mono ((closedBall_subset_closedBall
      (radiusAt_mem_Ioo C.radius_pos 0).2.le).trans (C.closedBall_subset
        q)))).isClosed).isOpen_compl

omit [T2Space P] [Finite ι] in
/-- The core misses the corners. -/
theorem not_mem_range_centre {x : P} (hx : x ∈ C.core) : x ∉ range C.centre := fun ⟨q, e⟩ =>
  hx (mem_iUnion.2 ⟨q, 0, mem_closedBall_self (radiusAt_mem_Ioo C.radius_pos 0).1.le, by
    rw [← C.chart_centre q, (C.chart q).left_inv (C.centre_mem q), e]⟩)

omit [T2Space P] [Finite ι] in
/-- The core is invariant. -/
theorem smul_mem_core (h : Γ) {x : P} (hx : x ∈ C.core) : h • x ∈ C.core := fun hc => hx <| by
  obtain ⟨q, w, hw, e⟩ := mem_iUnion.1 hc
  have hwt : w ∈ (C.chart q).target := C.closedBall_subset q
    (closedBall_subset_closedBall (radiusAt_mem_Ioo C.radius_pos 0).2.le hw)
  have hx' : h⁻¹ • (C.chart q).symm w = x := by rw [e, inv_smul_smul]
  have hs := C.smul_mem h⁻¹ q _ ((C.chart q).map_target hwt)
  refine mem_iUnion.2 ⟨q, C.rot h⁻¹ w, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 hw
  · rw [← hx', ← (C.chart q).left_inv hs, C.chart_smul h⁻¹ q _ ((C.chart q).map_target hwt),
      (C.chart q).right_inv hwt]

end CornerData

end CassonGordon

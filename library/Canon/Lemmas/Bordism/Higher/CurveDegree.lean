import Canon.Lemmas.Analysis.SignedZeroCount
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Order.Interval.Set.Infinite

/-!
# The degree of an oriented curve over an interval of the line

Let `M` be a curve in a normed space with a notion of positive tangent vector, and `f` a linear
functional whose restriction to `M` has compact preimages of the interval between two regular
values.  Then the signed numbers of points of `M` over the two values agree.  Classification
of curves is not used: finitely many arcs cover the compact part, their end points cut them into
finitely many pieces which are equal when they meet, each piece contributes the difference of an
indicator at its two ends, and an end over the open interval is the end of one piece and the
start of one piece.

## Main definitions and results

* `HigherBord.OrientedArcChart`: a parametrised arc of an oriented curve, with a linear coordinate.
* `HigherBord.orientedFibreCount`: the signed number of points over a value.
* `HigherBord.orientedFibreCount_eq`: it is the same at the two regular values.
-/

open Set Filter Topology

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An arc around the point `p` of a set `M` with positive vectors `Pos`: on the open set `W` the
set is the image of a differentiable curve with positive velocities, parametrised by the linear
coordinate `L`, measured from `p`. -/
structure OrientedArcChart (M : Set E) (Pos : E → E → Prop) (p : E) where
  /-- The half length of the parameter interval. -/
  δ : ℝ
  /-- The linear coordinate. -/
  L : E →L[ℝ] ℝ
  /-- The parametrisation. -/
  α : ℝ → E
  /-- The velocity. -/
  v : ℝ → E
  /-- The open set. -/
  W : Set E
  δ_pos : 0 < δ
  isOpen_W : IsOpen W
  mem_W : p ∈ W
  α_zero : α 0 = p
  hasDerivAt : ∀ s ∈ Ioo (-δ) δ, HasDerivAt α (v s) s
  pos : ∀ s ∈ Ioo (-δ) δ, Pos (α s) (v s)
  α_mem : ∀ s ∈ Ioo (-δ) δ, α s ∈ M ∩ W
  coord_α : ∀ s ∈ Ioo (-δ) δ, L (α s) = L p + s
  coord_mem : ∀ y ∈ M ∩ W, L y - L p ∈ Ioo (-δ) δ
  α_coord : ∀ y ∈ M ∩ W, α (L y - L p) = y

namespace OrientedArcChart

variable {M : Set E} {Pos : E → E → Prop} {p : E} (C : OrientedArcChart M Pos p)

/-- The coordinate of a point, measured from the centre of the arc. -/
def coord (y : E) : ℝ := C.L y - C.L p

/-- The coordinate is continuous. -/
theorem continuous_coord : Continuous C.coord :=
  C.L.continuous.sub continuous_const

/-- The coordinate of a point of the arc is its parameter. -/
theorem coord_apply {s : ℝ} (hs : s ∈ Ioo (-C.δ) C.δ) : C.coord (C.α s) = s := by
  rw [coord, C.coord_α s hs, add_sub_cancel_left]

/-- The coordinate of the centre is zero. -/
theorem coord_self : C.coord p = 0 := sub_self _

/-- The linear coordinate of the velocity is one. -/
theorem L_v {s : ℝ} (hs : s ∈ Ioo (-C.δ) C.δ) : C.L (C.v s) = 1 := by
  refine (C.L.hasFDerivAt.comp_hasDerivAt s (C.hasDerivAt s hs)).unique ?_
  exact ((hasDerivAt_id s).const_add (C.L p)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds hs) C.coord_α)

/-- The parametrisation is continuous on its interval. -/
theorem continuousOn_α : ContinuousOn C.α (Ioo (-C.δ) C.δ) := fun s hs =>
  (C.hasDerivAt s hs).continuousAt.continuousWithinAt

/-- The parametrisation is injective on its interval. -/
theorem injOn_α : InjOn C.α (Ioo (-C.δ) C.δ) := fun s hs s' hs' h => by
  rw [← C.coord_apply hs, h, C.coord_apply hs']

end OrientedArcChart

variable {M : Set E} {f : E →L[ℝ] ℝ} {Pos : E → E → Prop}

/-- The points of `M` over `t` at which some positive vector has an image under `f` of the sign
given by `b`: upwards for `true` and downwards for `false`. -/
def orientedFibre (M : Set E) (f : E →L[ℝ] ℝ) (Pos : E → E → Prop) (t : ℝ) (b : Bool) : Set E :=
  {x | x ∈ M ∧ f x = t ∧ ∃ u, Pos x u ∧ (if b then 0 < f u else f u < 0)}

/-- The signed number of points of `M` over `t`. -/
noncomputable def orientedFibreCount (M : Set E) (f : E →L[ℝ] ℝ) (Pos : E → E → Prop) (t : ℝ) :
    ℤ :=
  (orientedFibre M f Pos t true).ncard - (orientedFibre M f Pos t false).ncard

open Classical in
/-- The sign of a point of an oriented curve with respect to a functional. -/
noncomputable def orientedSign (f : E →L[ℝ] ℝ) (Pos : E → E → Prop) (x : E) : ℤ :=
  if ∃ u, Pos x u ∧ 0 < f u then 1 else -1

variable (hray : ∀ x u u', Pos x u → Pos x u' → ∃ r : ℝ, 0 < r ∧ u' = r • u)

include hray

/-- The sign at a point is read off any positive vector. -/
theorem orientedSign_eq {x u : E} (hu : Pos x u) :
    orientedSign f Pos x = if 0 < f u then 1 else -1 := by
  classical
  refine if_congr ⟨?_, fun h => ⟨u, hu, h⟩⟩ rfl rfl
  rintro ⟨u', hu', h⟩
  obtain ⟨r, hr, rfl⟩ := hray x u u' hu hu'
  rw [map_smul, smul_eq_mul] at h
  exact pos_of_mul_pos_right h hr.le

/-- Over a value of which every point is regular, the signed number of points is the sum of the
signs. -/
theorem orientedFibreCount_eq_sum {t : ℝ} (S : Finset E) (hS : ∀ x, x ∈ S ↔ x ∈ M ∧ f x = t)
    (hreg : ∀ x ∈ M, f x = t → ∃ u, Pos x u ∧ f u ≠ 0) :
    orientedFibreCount M f Pos t = ∑ x ∈ S, orientedSign f Pos x := by
  classical
  have key : ∀ x ∈ S, ∀ b : Bool, x ∈ orientedFibre M f Pos t b ↔
      orientedSign f Pos x = if b then 1 else -1 := by
    intro x hx b
    obtain ⟨hxM, hxt⟩ := (hS x).1 hx
    obtain ⟨u, hu, hu0⟩ := hreg x hxM hxt
    rw [orientedSign_eq hray hu]
    constructor
    · rintro ⟨-, -, u', hu', h⟩
      obtain ⟨r, hr, rfl⟩ := hray x u u' hu hu'
      rw [map_smul, smul_eq_mul] at h
      cases b
      · rw [if_neg fun h' => (mul_pos hr h').not_gt h]
        rfl
      · rw [if_pos (pos_of_mul_pos_right h hr.le)]
        rfl
    · intro h
      refine ⟨hxM, hxt, u, hu, ?_⟩
      rcases lt_or_gt_of_ne hu0 with hn | hp
      · rw [if_neg hn.not_gt] at h
        cases b
        · exact hn
        · norm_num at h
      · rw [if_pos hp] at h
        cases b
        · norm_num at h
        · exact hp
  have hset : ∀ b : Bool, orientedFibre M f Pos t b =
      ↑(S.filter fun x => orientedSign f Pos x = if b then 1 else -1) := fun b => by
    ext x
    rw [Finset.coe_filter]
    exact ⟨fun h => ⟨(hS x).2 ⟨h.1, h.2.1⟩, (key x ((hS x).2 ⟨h.1, h.2.1⟩) b).1 h⟩,
      fun h => (key x h.1 b).2 h.2⟩
  rw [orientedFibreCount, hset, hset, ncard_coe_finset, ncard_coe_finset]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x => orientedSign f Pos x = 1),
    Finset.sum_congr rfl fun x hx => (Finset.mem_filter.1 hx).2,
    Finset.filter_congr (p := fun x => ¬ orientedSign f Pos x = 1)
      (q := fun x => orientedSign f Pos x = -1) fun x _ => ?_,
    Finset.sum_congr (s₁ := S.filter fun x => orientedSign f Pos x = -1) rfl
      fun x hx => (Finset.mem_filter.1 hx).2]
  · simp [sub_eq_add_neg]
  · unfold orientedSign
    split_ifs <;> norm_num

variable (hchart : ∀ p ∈ M, Nonempty (OrientedArcChart M Pos p))

include hchart

/-- A compact fibre with regular points is finite. -/
theorem finite_orientedFibre {t : ℝ} (hK : IsCompact {x | x ∈ M ∧ f x = t})
    (hreg : ∀ x ∈ M, f x = t → ∃ u, Pos x u ∧ f u ≠ 0) : {x | x ∈ M ∧ f x = t}.Finite := by
  refine hK.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 ?_))
  rintro p ⟨hp, hpt⟩
  obtain ⟨C⟩ := hchart p hp
  have h0 : (0 : ℝ) ∈ Ioo (-C.δ) C.δ := ⟨neg_lt_zero.2 C.δ_pos, C.δ_pos⟩
  obtain ⟨u, hu, hu0⟩ := hreg p hp hpt
  obtain ⟨r, hr, hvr⟩ := hray p u (C.v 0) hu (by simpa [C.α_zero] using C.pos 0 h0)
  have hd : HasDerivAt (fun s => f (C.α s)) (f (C.v 0)) 0 :=
    f.hasFDerivAt.comp_hasDerivAt 0 (C.hasDerivAt 0 h0)
  have hne : ∀ᶠ s in 𝓝[≠] (0 : ℝ), f (C.α s) ≠ t :=
    hd.eventually_ne (by rw [hvr, map_smul]; exact smul_ne_zero hr.ne' hu0)
  rw [eventually_nhdsWithin_iff] at hne
  have h1 : ∀ᶠ y in 𝓝 p, C.coord y ≠ 0 → f (C.α (C.coord y)) ≠ t :=
    (C.continuous_coord.tendsto p).eventually (by rwa [C.coord_self])
  rw [← disjoint_iff, disjoint_principal_right]
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (C.isOpen_W.mem_nhds C.mem_W), self_mem_nhdsWithin]
    with y hy hyW hyp hyS
  have hyM : y ∈ M ∩ C.W := ⟨hyS.1, hyW⟩
  refine hy (fun h => hyp ?_) ?_
  · rw [mem_singleton_iff, ← C.α_coord y hyM, show C.L y - C.L p = 0 from h, C.α_zero]
  · rw [show C.coord y = C.L y - C.L p from rfl, C.α_coord y hyM]
    exact hyS.2

/-- **The degree of a curve.** If the part of an oriented curve between the values `t₀` and `t₁`
of a linear functional is compact and every point over these two values is regular, then the
signed numbers of points over the two values agree. -/
theorem orientedFibreCount_eq {t₀ t₁ : ℝ}
    (hK : IsCompact {x | x ∈ M ∧ f x ∈ uIcc t₀ t₁})
    (hreg : ∀ x ∈ M, f x = t₀ ∨ f x = t₁ → ∃ u, Pos x u ∧ f u ≠ 0) :
    orientedFibreCount M f Pos t₀ = orientedFibreCount M f Pos t₁ := by
  classical
  rcases Set.eq_empty_or_nonempty M with rfl | ⟨x₀, hx₀⟩
  · simp [orientedFibreCount, orientedFibre]
  have : Nonempty M := ⟨⟨x₀, hx₀⟩⟩
  have hfin : ∀ t, t = t₀ ∨ t = t₁ → {x | x ∈ M ∧ f x = t}.Finite := by
    intro t ht
    refine finite_orientedFibre hray hchart ?_
      (fun x hx hxt => hreg x hx (ht.imp hxt.trans hxt.trans))
    have hmem : t ∈ uIcc t₀ t₁ := by rcases ht with rfl | rfl <;> simp
    have heq : {x | x ∈ M ∧ f x = t} = {x | x ∈ M ∧ f x ∈ uIcc t₀ t₁} ∩ f ⁻¹' {t} := by
      ext x
      exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hmem⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [heq]
    exact hK.inter_right (isClosed_singleton.preimage f.continuous)
  let C : ∀ p : M, OrientedArcChart M Pos p := fun p => (hchart p p.2).some
  -- arcs whose end points avoid the two fibres
  have hη : ∀ p : M, ∃ η ∈ Ioo 0 (C p).δ, ∀ s, s = η ∨ s = -η →
      f ((C p).α s) ≠ t₀ ∧ f ((C p).α s) ≠ t₁ := by
    intro p
    let B : Set ℝ := (C p).coord '' ({x | x ∈ M ∧ f x = t₀} ∪ {x | x ∈ M ∧ f x = t₁})
    have hB : (B ∪ Neg.neg '' B).Finite :=
      (((hfin t₀ (.inl rfl)).union (hfin t₁ (.inr rfl))).image _).union
        ((((hfin t₀ (.inl rfl)).union (hfin t₁ (.inr rfl))).image _).image _)
    obtain ⟨η, hη, hηB⟩ := ((Ioo_infinite (C p).δ_pos).sdiff hB).nonempty
    refine ⟨η, hη, fun s hs => ?_⟩
    have hsI : s ∈ Ioo (-(C p).δ) (C p).δ := by
      rcases hs with rfl | rfl <;> constructor <;> linarith [hη.1, hη.2]
    have hsB : s ∉ B := fun h => hηB <| by
      rcases hs with rfl | rfl
      · exact .inl h
      · exact .inr ⟨-η, h, neg_neg η⟩
    exact ⟨fun h => hsB ⟨_, .inl ⟨((C p).α_mem s hsI).1, h⟩, (C p).coord_apply hsI⟩,
      fun h => hsB ⟨_, .inr ⟨((C p).α_mem s hsI).1, h⟩, (C p).coord_apply hsI⟩⟩
  choose η hη hηf using hη
  let U : M → Set E := fun p => (C p).W ∩ (C p).coord ⁻¹' Ioo (-η p) (η p)
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover U
    (fun p => (C p).isOpen_W.inter (isOpen_Ioo.preimage (C p).continuous_coord))
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx.1⟩, (C _).mem_W,
      show (C ⟨x, hx.1⟩).coord x ∈ Ioo _ _ by
        rw [(C ⟨x, hx.1⟩).coord_self]; exact ⟨neg_lt_zero.2 (hη _).1, (hη _).1⟩⟩)
  have hsub : ∀ p : M, Icc (-η p) (η p) ⊆ Ioo (-(C p).δ) (C p).δ := fun p s hs =>
    ⟨(neg_lt_neg (hη p).2).trans_le hs.1, hs.2.trans_lt (hη p).2⟩
  have hIoo : ∀ (p : M) {x : E}, x ∈ M → x ∈ U p →
      (C p).coord x ∈ Icc (-η p) (η p) ∧ (C p).α ((C p).coord x) = x := fun p x hxM hx =>
    ⟨Ioo_subset_Icc_self hx.2, (C p).α_coord x ⟨hxM, hx.1⟩⟩
  -- the finitely many ends of arcs, and the parameters at which an arc is cut
  let E₀ : Finset E := I.image (fun p => (C p).α (η p)) ∪ I.image (fun p => (C p).α (-η p))
  have hE₀ : ∀ e ∈ E₀, e ∈ M ∧ f e ≠ t₀ ∧ f e ≠ t₁ := by
    intro e he
    obtain ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩ := (Finset.mem_union.1 he).imp Finset.mem_image.1
      Finset.mem_image.1
    · exact ⟨((C p).α_mem _ (hsub p ⟨by linarith [(hη p).1], le_rfl⟩)).1, hηf p _ (.inl rfl)⟩
    · exact ⟨((C p).α_mem _ (hsub p ⟨le_rfl, by linarith [(hη p).1]⟩)).1, hηf p _ (.inr rfl)⟩
  let Z : M → Finset ℝ := fun p => (E₀.image (C p).coord).filter
    fun s => s ∈ Icc (-η p) (η p) ∧ (C p).α s ∈ E₀
  have hZ : ∀ p s, s ∈ Z p ↔ s ∈ Icc (-η p) (η p) ∧ (C p).α s ∈ E₀ := fun p s =>
    ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨_, h.2, (C p).coord_apply (hsub p h.1)⟩, h⟩⟩
  -- the pieces
  let T : Finset (M × ℝ × ℝ) := (I.biUnion fun p => ((Z p) ×ˢ (Z p)).image fun cd => (p, cd)).filter
    fun q => q.2.1 < q.2.2 ∧ ∀ z ∈ Z q.1, ¬ (q.2.1 < z ∧ z < q.2.2)
  have hT : ∀ p c d, (p, c, d) ∈ T ↔
      p ∈ I ∧ c ∈ Z p ∧ d ∈ Z p ∧ c < d ∧ ∀ z ∈ Z p, ¬ (c < z ∧ z < d) := by
    intro p c d
    simp only [T, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨p', hp', c', d', ⟨hc, hd⟩, rfl, rfl, rfl⟩, h⟩
      exact ⟨hp', hc, hd, h⟩
    · rintro ⟨hp, hc, hd, h⟩
      exact ⟨⟨p, hp, c, d, ⟨hc, hd⟩, rfl, rfl, rfl⟩, h⟩
  let img : M × ℝ × ℝ → Set E := fun q => (C q.1).α '' Ioo q.2.1 q.2.2
  -- a parameter away from the cuts lies in a piece
  have hlocate : ∀ p ∈ I, ∀ s ∈ Ioo (-η p) (η p), s ∉ Z p →
      ∃ c d, (p, c, d) ∈ T ∧ s ∈ Ioo c d := by
    intro p hp s hs hsZ
    have hl : ((Z p).filter (· < s)).Nonempty := ⟨-η p, Finset.mem_filter.2 ⟨(hZ p _).2
      ⟨⟨le_rfl, by linarith [(hη p).1]⟩,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩, hs.1⟩⟩
    have hr : ((Z p).filter (s < ·)).Nonempty := ⟨η p, Finset.mem_filter.2 ⟨(hZ p _).2
      ⟨⟨by linarith [(hη p).1], le_rfl⟩,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)⟩, hs.2⟩⟩
    obtain ⟨hcZ, hcs⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hl)
    obtain ⟨hdZ, hsd⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hr)
    refine ⟨_, _, (hT p _ _).2 ⟨hp, hcZ, hdZ, hcs.trans hsd, fun z hz hzz => ?_⟩, hcs, hsd⟩
    rcases lt_trichotomy z s with h | h | h
    · exact (Finset.le_max' _ z (Finset.mem_filter.2 ⟨hz, h⟩)).not_gt hzz.1
    · exact hsZ (h ▸ hz)
    · exact (Finset.min'_le _ z (Finset.mem_filter.2 ⟨hz, h⟩)).not_gt hzz.2
  -- the pieces on the two sides of a cut
  have hleft : ∀ p ∈ I, ∀ s ∈ Z p, -η p < s → ∃ c, (p, c, s) ∈ T := by
    intro p hp s hs hlt
    have hl : ((Z p).filter (· < s)).Nonempty := ⟨-η p, Finset.mem_filter.2 ⟨(hZ p _).2
      ⟨⟨le_rfl, by linarith [(hη p).1]⟩,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩, hlt⟩⟩
    obtain ⟨hcZ, hcs⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hl)
    exact ⟨_, (hT p _ _).2 ⟨hp, hcZ, hs, hcs, fun z hz hzz =>
      (Finset.le_max' _ z (Finset.mem_filter.2 ⟨hz, hzz.2⟩)).not_gt hzz.1⟩⟩
  have hright : ∀ p ∈ I, ∀ s ∈ Z p, s < η p → ∃ d, (p, s, d) ∈ T := by
    intro p hp s hs hlt
    have hr : ((Z p).filter (s < ·)).Nonempty := ⟨η p, Finset.mem_filter.2 ⟨(hZ p _).2
      ⟨⟨by linarith [(hη p).1], le_rfl⟩,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)⟩, hlt⟩⟩
    obtain ⟨hdZ, hsd⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hr)
    exact ⟨_, (hT p _ _).2 ⟨hp, hs, hdZ, hsd, fun z hz hzz =>
      (Finset.min'_le _ z (Finset.mem_filter.2 ⟨hz, hzz.1⟩)).not_gt hzz.2⟩⟩
  have hIcc : ∀ {q}, q ∈ T → Icc q.2.1 q.2.2 ⊆ Icc (-η q.1) (η q.1) := fun {q} hq =>
    Icc_subset_Icc (((hZ _ _).1 ((hT q.1 q.2.1 q.2.2).1 hq).2.1).1.1)
      (((hZ _ _).1 ((hT q.1 q.2.1 q.2.2).1 hq).2.2.1).1.2)
  have hnotE : ∀ {q}, q ∈ T → ∀ s ∈ Ioo q.2.1 q.2.2, (C q.1).α s ∉ E₀ := fun {q} hq s hs he =>
    ((hT q.1 q.2.1 q.2.2).1 hq).2.2.2.2 s ((hZ _ _).2 ⟨hIcc hq (Ioo_subset_Icc_self hs), he⟩) hs
  -- two pieces that meet are equal
  have hsubset : ∀ {q q'}, q ∈ T → q' ∈ T → (img q ∩ img q').Nonempty → img q ⊆ img q' := by
    intro q q' hq hq' hne
    have hpre : IsPreconnected (img q) := isPreconnected_Ioo.image _
      ((C q.1).continuousOn_α.mono ((Ioo_subset_Icc_self.trans (hIcc hq)).trans (hsub _)))
    let Kc : Set E := (C q'.1).α '' Icc q'.2.1 q'.2.2
    have hKc : IsCompact Kc := isCompact_Icc.image_of_continuousOn
      ((C q'.1).continuousOn_α.mono ((hIcc hq').trans (hsub _)))
    let u : Set E := (C q'.1).W ∩ (C q'.1).coord ⁻¹' Ioo q'.2.1 q'.2.2
    have hu : M ∩ u = img q' := by
      ext x
      constructor
      · rintro ⟨hxM, hxW, hxc⟩
        exact ⟨_, hxc, (C q'.1).α_coord x ⟨hxM, hxW⟩⟩
      · rintro ⟨s, hs, rfl⟩
        have hsI := hsub _ (hIcc hq' (Ioo_subset_Icc_self hs))
        exact ⟨((C q'.1).α_mem s hsI).1, ((C q'.1).α_mem s hsI).2,
          show (C q'.1).coord ((C q'.1).α s) ∈ _ by rw [(C q'.1).coord_apply hsI]; exact hs⟩
    have hqM : img q ⊆ M := by
      rintro x ⟨s, hs, rfl⟩
      exact ((C q.1).α_mem s (hsub _ (hIcc hq (Ioo_subset_Icc_self hs)))).1
    obtain ⟨x, hxq, hxq'⟩ := hne
    have hxu : x ∈ M ∩ u := hu.symm ▸ hxq'
    have hcov : img q ⊆ u ∪ Kcᶜ := by
      intro y hy
      by_cases hyK : y ∈ Kc
      · left
        obtain ⟨s, hs, rfl⟩ := hyK
        obtain ⟨s₁, hs₁, hs₁'⟩ := hy
        have hnE : (C q'.1).α s ∉ E₀ := hs₁' ▸ hnotE hq s₁ hs₁
        obtain ⟨-, hcZ, hdZ, -, -⟩ := (hT q'.1 q'.2.1 q'.2.2).1 hq'
        have hs' : s ∈ Ioo q'.2.1 q'.2.2 :=
          ⟨lt_of_le_of_ne hs.1 fun e => hnE (e ▸ ((hZ _ _).1 hcZ).2),
            lt_of_le_of_ne hs.2 fun e => hnE (e.symm ▸ ((hZ _ _).1 hdZ).2)⟩
        exact (hu.symm ▸ (⟨s, hs', rfl⟩ : (C q'.1).α s ∈ img q') : _ ∈ M ∩ u).2
      · exact .inr hyK
    have hdisj : img q ∩ (u ∩ Kcᶜ) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro y ⟨hy, hyu, hyK⟩
      obtain ⟨s, hs, rfl⟩ := (hu ▸ ⟨hqM hy, hyu⟩ : y ∈ img q')
      exact hyK ⟨s, Ioo_subset_Icc_self hs, rfl⟩
    have hu_open : IsOpen u :=
      (C q'.1).isOpen_W.inter (isOpen_Ioo.preimage (C q'.1).continuous_coord)
    rcases isPreconnected_iff_subset_of_disjoint.1 hpre u Kcᶜ hu_open hKc.isClosed.isOpen_compl
        hcov hdisj with h | h
    · exact fun y hy => hu ▸ ⟨hqM hy, h hy⟩
    · obtain ⟨s, hs, hsx⟩ := hxq'
      exact absurd ⟨s, Ioo_subset_Icc_self hs, hsx⟩ (h hxq)
  have heq : ∀ {q q'}, q ∈ T → q' ∈ T → (img q ∩ img q').Nonempty → img q = img q' :=
    fun hq hq' h => Subset.antisymm (hsubset hq hq' h) (hsubset hq' hq (inter_comm _ _ ▸ h))
  let P : Finset (Set E) := T.image img
  have hrep : ∀ O ∈ P, ∃ q ∈ T, img q = O := fun O hO => Finset.mem_image.1 hO
  choose! rep hrepT hrepimg using hrep
  let hi : Set E → E := fun O => (C (rep O).1).α (rep O).2.2
  let lo : Set E → E := fun O => (C (rep O).1).α (rep O).2.1
  have hhiE : ∀ O ∈ P, hi O ∈ E₀ := fun O hO =>
    ((hZ _ _).1 ((hT _ _ _).1 (hrepT O hO)).2.2.1).2
  have hloE : ∀ O ∈ P, lo O ∈ E₀ := fun O hO =>
    ((hZ _ _).1 ((hT _ _ _).1 (hrepT O hO)).2.1).2
  -- every piece contributes the change of the indicator
  have hpiece : ∀ t, (t = t₀ ∨ t = t₁) → ∀ S : Finset E, (∀ x, x ∈ S ↔ x ∈ M ∧ f x = t) →
      ∑ x ∈ S, orientedSign f Pos x =
        ∑ O ∈ P, ((if 0 < f (hi O) - t then 1 else 0) - (if 0 < f (lo O) - t then 1 else 0)) := by
    intro t ht S hS
    have hne : ∀ e ∈ E₀, f e ≠ t := fun e he => by
      rcases ht with rfl | rfl
      · exact (hE₀ e he).2.1
      · exact (hE₀ e he).2.2
    have hex : ∀ x ∈ S, ∃ q ∈ T, x ∈ img q := by
      intro x hx
      obtain ⟨hxM, hxt⟩ := (hS x).1 hx
      obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.1 (hI ⟨hxM, by
        rw [hxt]; rcases ht with rfl | rfl <;> simp⟩)
      obtain ⟨hsI, hsx⟩ := hIoo p hxM hxU
      obtain ⟨c, d, hq, hs⟩ := hlocate p hp _ hxU.2 fun hz =>
        hne _ ((hZ _ _).1 hz).2 (by rw [hsx, hxt])
      exact ⟨(p, c, d), hq, _, hs, hsx⟩
    choose! pc hpcT hpcx using hex
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => img (pc x)) (t := P)
      fun x hx => Finset.mem_image_of_mem _ (hpcT x hx)]
    refine Finset.sum_congr rfl fun O hO => ?_
    rcases hq' : rep O with ⟨p, c, d⟩
    have hqT : (p, c, d) ∈ T := hq' ▸ hrepT O hO
    have hqO : img (p, c, d) = O := hq' ▸ hrepimg O hO
    obtain ⟨-, hcZ, hdZ, hcd, -⟩ := (hT p c d).1 hqT
    have hI' : Icc c d ⊆ Ioo (-(C p).δ) (C p).δ := (hIcc hqT).trans (hsub p)
    let g : ℝ → ℝ := fun s => f ((C p).α s) - t
    have hg : ∀ s ∈ Icc c d, HasDerivAt g (f ((C p).v s)) s := fun s hs =>
      (f.hasFDerivAt.comp_hasDerivAt s ((C p).hasDerivAt s (hI' hs))).sub_const t
    have hgc : g c ≠ 0 := sub_ne_zero.2 (hne _ ((hZ _ _).1 hcZ).2)
    have hgd : g d ≠ 0 := sub_ne_zero.2 (hne _ ((hZ _ _).1 hdZ).2)
    have hgcont : ContinuousOn g (Icc c d) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
    have hgz : ∀ s ∈ Icc c d, g s = 0 → deriv g s ≠ 0 := by
      intro s hs h0
      rw [(hg s hs).deriv]
      obtain ⟨u, hu, hu0⟩ := hreg _ ((C p).α_mem s (hI' hs)).1
        (ht.imp (sub_eq_zero.1 h0).trans (sub_eq_zero.1 h0).trans)
      obtain ⟨r, hr, hv⟩ := hray _ u _ hu ((C p).pos s (hI' hs))
      rw [hv, map_smul]
      exact smul_ne_zero hr.ne' hu0
    let R : Finset ℝ := (SignedZeroCount.finite_zeros hgcont hgz).toFinset
    have hR : ∀ s, s ∈ R ↔ s ∈ Icc c d ∧ g s = 0 := fun s => Set.Finite.mem_toFinset _
    have hfib : S.filter (fun x => img (pc x) = O) = R.image (C p).α := by
      ext x
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hxS, hxO⟩
        obtain ⟨s, hs, rfl⟩ := (hqO.trans hxO.symm).symm ▸ hpcx x hxS
        exact ⟨s, (hR s).2 ⟨Ioo_subset_Icc_self hs, sub_eq_zero.2 ((hS _).1 hxS).2⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨hsI, hs0⟩ := (hR s).1 hs
        have hxS : (C p).α s ∈ S := (hS _).2 ⟨((C p).α_mem s (hI' hsI)).1, sub_eq_zero.1 hs0⟩
        have hs' : s ∈ Ioo c d := ⟨lt_of_le_of_ne hsI.1 fun e => hgc (e ▸ hs0),
          lt_of_le_of_ne hsI.2 fun e => hgd (e ▸ hs0)⟩
        exact ⟨hxS, (heq (hpcT _ hxS) hqT ⟨_, hpcx _ hxS, s, hs', rfl⟩).trans hqO⟩
    rw [hfib, Finset.sum_image fun s hs s' hs' e => (C p).injOn_α (hI' ((hR s).1 hs).1)
      (hI' ((hR s').1 hs').1) e]
    have hsum := SignedZeroCount.sum_eq hcd.le hgcont hgz hgc hgd R hR
    have hsign : ∀ s ∈ R, orientedSign f Pos ((C p).α s) = SignedZeroCount.zeroSign g s :=
      fun s hs => by
        rw [orientedSign_eq hray ((C p).pos s (hI' ((hR s).1 hs).1)), SignedZeroCount.zeroSign,
          (hg s ((hR s).1 hs).1).deriv]
    rw [Finset.sum_congr rfl hsign, hsum]
    simp only [g, hi, lo]
    have h1 : (C (rep O).1).α (rep O).2.1 = (C p).α c := by rw [hq']
    have h2 : (C (rep O).1).α (rep O).2.2 = (C p).α d := by rw [hq']
    simp only [h1, h2]
  -- an end over the open interval is the upper end of one piece and the lower end of one piece
  let Δ : E → ℤ := fun e => (if 0 < f e - t₁ then 1 else 0) - (if 0 < f e - t₀ then 1 else 0)
  have hΔ : ∀ e ∈ E₀, Δ e ≠ 0 → ∃ j ∈ I, e ∈ U j := by
    intro e he hne
    obtain ⟨hM, h0, h1⟩ := hE₀ e he
    have hmem : f e ∈ uIcc t₀ t₁ := by
      by_contra hout
      apply hne
      rw [mem_uIcc, not_or] at hout
      simp only [Δ, sub_pos]
      split_ifs with ha hb hb
      · simp
      · exact absurd ⟨le_of_lt ha, not_lt.1 hb⟩ hout.2
      · exact absurd ⟨le_of_lt hb, not_lt.1 ha⟩ hout.1
      · simp
    obtain ⟨j, hj, hjU⟩ := mem_iUnion₂.1 (hI ⟨hM, hmem⟩)
    exact ⟨j, hj, hjU⟩
  have hside : ∀ q ∈ T, ∀ j ∈ I,
      (∀ c, (j, c, (C j).coord ((C q.1).α q.2.2)) ∈ T → (C q.1).α q.2.2 ∈ U j →
        img q = img (j, c, (C j).coord ((C q.1).α q.2.2))) ∧
      ∀ d, (j, (C j).coord ((C q.1).α q.2.1), d) ∈ T → (C q.1).α q.2.1 ∈ U j →
        img q = img (j, (C j).coord ((C q.1).α q.2.1), d) := by
    intro q hq j hj
    obtain ⟨-, hcZ, hdZ, hcd, -⟩ := (hT q.1 q.2.1 q.2.2).1 hq
    have hder : ∀ s ∈ Icc (-η q.1) (η q.1), (C q.1).α s ∈ U j →
        HasDerivAt (fun r => (C j).coord ((C q.1).α r)) ((C j).L ((C q.1).v s)) s ∧
          0 < (C j).L ((C q.1).v s) ∧ ∀ᶠ r in 𝓝 s, (C q.1).α r ∈ U j := by
      intro s hs hU
      have hsI := hsub _ hs
      refine ⟨((C j).L.hasFDerivAt.comp_hasDerivAt s ((C q.1).hasDerivAt s hsI)).sub_const _,
        ?_, ((C q.1).hasDerivAt s hsI).continuousAt.preimage_mem_nhds
          (((C j).isOpen_W.inter (isOpen_Ioo.preimage (C j).continuous_coord)).mem_nhds hU)⟩
      have hjI : (C j).coord ((C q.1).α s) ∈ Ioo (-(C j).δ) (C j).δ :=
        hsub j (Ioo_subset_Icc_self hU.2)
      have hpos := (C j).pos _ hjI
      rw [show (C j).coord ((C q.1).α s) = (C j).L ((C q.1).α s) - (C j).L j from rfl,
        (C j).α_coord _ ⟨((C q.1).α_mem s hsI).1, hU.1⟩] at hpos
      obtain ⟨r, hr, hv⟩ := hray _ _ _ hpos ((C q.1).pos s hsI)
      rw [hv, map_smul, smul_eq_mul, show (C j).L j = (C j).L (j : E) from rfl]
      exact mul_pos hr (lt_of_lt_of_eq one_pos ((C j).L_v hjI).symm)
    have hback : ∀ r, r ∈ Icc (-η q.1) (η q.1) → (C q.1).α r ∈ U j →
        (C j).α ((C j).coord ((C q.1).α r)) = (C q.1).α r := fun r hr hU =>
      (C j).α_coord _ ⟨((C q.1).α_mem r (hsub _ hr)).1, hU.1⟩
    refine ⟨fun c hc hU => ?_, fun d hd hU => ?_⟩
    · obtain ⟨hd', hpos, hev⟩ := hder _ ((hZ _ _).1 hdZ).1 hU
      have hd0 := hd'.sub_const ((C j).coord ((C q.1).α q.2.2))
      obtain ⟨hlt, -⟩ := SignedZeroCount.eventually_sign
        (g := fun r => (C j).coord ((C q.1).α r) - (C j).coord ((C q.1).α q.2.2)) (sub_self _)
        (by rw [hd0.deriv]; exact hpos.ne')
      rw [hd0.deriv] at hlt
      have hcj : c < (C j).coord ((C q.1).α q.2.2) := ((hT _ _ _).1 hc).2.2.2.1
      have hgt : ∀ᶠ r in 𝓝[<] q.2.2, c < (C j).coord ((C q.1).α r) :=
        (hd'.continuousAt.eventually (eventually_gt_nhds hcj)).filter_mono nhdsWithin_le_nhds
      obtain ⟨r, ⟨⟨⟨hr1, hr2⟩, hrU⟩, hr3⟩, hr4, hr5⟩ :=
        ((((show ∀ᶠ r in 𝓝[<] q.2.2, r ∈ Ioo q.2.1 q.2.2 from Ioo_mem_nhdsLT hcd).and
          (hev.filter_mono nhdsWithin_le_nhds)).and hgt).and hlt).exists
      refine heq hq hc ⟨_, ⟨r, ⟨hr1, hr2⟩, rfl⟩, _, ⟨hr3, ?_⟩,
        hback r (hIcc hq ⟨hr1.le, hr2.le⟩) hrU⟩
      rcases lt_trichotomy ((C j).coord ((C q.1).α r)) ((C j).coord ((C q.1).α q.2.2))
        with h | h | h
      · exact h
      · exact absurd (sub_eq_zero.2 h) hr5
      · exact absurd (hr4.1 (sub_pos.2 h)) hpos.not_gt
    · obtain ⟨hd', hpos, hev⟩ := hder _ ((hZ _ _).1 hcZ).1 hU
      have hd0 := hd'.sub_const ((C j).coord ((C q.1).α q.2.1))
      obtain ⟨-, hgt⟩ := SignedZeroCount.eventually_sign
        (g := fun r => (C j).coord ((C q.1).α r) - (C j).coord ((C q.1).α q.2.1)) (sub_self _)
        (by rw [hd0.deriv]; exact hpos.ne')
      rw [hd0.deriv] at hgt
      have hjd : (C j).coord ((C q.1).α q.2.1) < d := ((hT _ _ _).1 hd).2.2.2.1
      have hlt : ∀ᶠ r in 𝓝[>] q.2.1, (C j).coord ((C q.1).α r) < d :=
        (hd'.continuousAt.eventually (eventually_lt_nhds hjd)).filter_mono nhdsWithin_le_nhds
      obtain ⟨r, ⟨⟨⟨hr1, hr2⟩, hrU⟩, hr3⟩, hr4, hr5⟩ :=
        ((((show ∀ᶠ r in 𝓝[>] q.2.1, r ∈ Ioo q.2.1 q.2.2 from Ioo_mem_nhdsGT hcd).and
          (hev.filter_mono nhdsWithin_le_nhds)).and hlt).and hgt).exists
      exact heq hq hd ⟨_, ⟨r, ⟨hr1, hr2⟩, rfl⟩, _, ⟨sub_pos.1 (hr4.2 hpos), hr3⟩,
        hback r (hIcc hq ⟨hr1.le, hr2.le⟩) hrU⟩
  -- at such an end the two sides are different pieces
  have htwo : ∀ e ∈ E₀, Δ e ≠ 0 → ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧
      (∀ O ∈ P, hi O = e ↔ O = A) ∧ ∀ O ∈ P, lo O = e ↔ O = B := by
    intro e he hne
    obtain ⟨j, hj, hU⟩ := hΔ e he hne
    obtain ⟨hse, hα⟩ := hIoo j (hE₀ e he).1 hU
    have hZe : (C j).coord e ∈ Z j := (hZ _ _).2 ⟨hse, hα.symm ▸ he⟩
    obtain ⟨c, hc⟩ := hleft j hj _ hZe hU.2.1
    obtain ⟨d, hd⟩ := hright j hj _ hZe hU.2.2
    have hP : ∀ q ∈ T, img q ∈ P := fun q hq => Finset.mem_image_of_mem _ hq
    have hAB : img (j, c, (C j).coord e) ≠ img (j, (C j).coord e, d) := by
      intro h
      obtain ⟨-, -, -, hclt, -⟩ := (hT _ _ _).1 hc
      obtain ⟨r, hr⟩ := nonempty_Ioo.2 hclt
      obtain ⟨r', hr', hrr⟩ := h.le (⟨r, hr, rfl⟩ : (C j).α r ∈ img (j, c, (C j).coord e))
      exact (hr.2.trans hr'.1).ne' ((C j).injOn_α
        (hsub j (hIcc hd (Ioo_subset_Icc_self hr')))
        (hsub j (hIcc hc (Ioo_subset_Icc_self hr))) hrr)
    -- the two ends of a piece do not depend on the parametrisation
    have hmeet : ∀ O ∈ P, ∀ q ∈ T, img q = O → (C q.1).α q.2.1 = e ∨ (C q.1).α q.2.2 = e →
        hi O = e ∨ lo O = e := by
      intro O hO q hq hqO hq2
      have hsubI : ∀ {q'}, q' ∈ T → Icc q'.2.1 q'.2.2 ⊆ Ioo (-(C q'.1).δ) (C q'.1).δ :=
        fun hq' => (hIcc hq').trans (hsub _)
      have hcl : e ∈ closure O := by
        have hlt := ((hT q.1 q.2.1 q.2.2).1 hq).2.2.2.1
        have hcont : ContinuousOn (C q.1).α (closure (Ioo q.2.1 q.2.2)) := by
          rw [closure_Ioo hlt.ne]
          exact (C q.1).continuousOn_α.mono (hsubI hq)
        rw [← hqO]
        apply hcont.image_closure
        rw [closure_Ioo hlt.ne]
        rcases hq2 with h | h
        · exact ⟨q.2.1, left_mem_Icc.2 hlt.le, h⟩
        · exact ⟨q.2.2, right_mem_Icc.2 hlt.le, h⟩
      have hrO := hrepT O hO
      have hcl' : closure O ⊆ (C (rep O).1).α '' Icc (rep O).2.1 (rep O).2.2 := by
        refine closure_minimal ?_ (isCompact_Icc.image_of_continuousOn
          ((C _).continuousOn_α.mono (hsubI hrO))).isClosed
        conv_lhs => rw [← hrepimg O hO]
        exact image_mono Ioo_subset_Icc_self
      obtain ⟨s, hs, hse'⟩ := hcl' hcl
      rcases eq_or_lt_of_le hs.1 with h | h
      · exact .inr (show (C (rep O).1).α _ = e by rw [h]; exact hse')
      rcases eq_or_lt_of_le hs.2 with h' | h'
      · exact .inl (show (C (rep O).1).α _ = e by rw [← h']; exact hse')
      · exact absurd (hse' ▸ he) (hnotE hrO s ⟨h, h'⟩)
    have hiu : ∀ O ∈ P, hi O = e → O = img (j, c, (C j).coord e) := fun O hO h => by
      have := (hside _ (hrepT O hO) j hj).1 c
      rw [show (C (rep O).1).α (rep O).2.2 = e from h] at this
      rw [← this hc hU, hrepimg O hO]
    have hlu : ∀ O ∈ P, lo O = e → O = img (j, (C j).coord e, d) := fun O hO h => by
      have := (hside _ (hrepT O hO) j hj).2 d
      rw [show (C (rep O).1).α (rep O).2.1 = e from h] at this
      rw [← this hd hU, hrepimg O hO]
    refine ⟨_, hP _ hc, _, hP _ hd, hAB, fun O hO => ⟨hiu O hO, ?_⟩,
      fun O hO => ⟨hlu O hO, ?_⟩⟩
    · rintro rfl
      rcases hmeet _ hO _ hc rfl (.inr hα) with h | h
      · exact h
      · exact absurd (hlu _ hO h) hAB
    · rintro rfl
      rcases hmeet _ hO _ hd rfl (.inl hα) with h | h
      · exact absurd (hiu _ hO h).symm hAB
      · exact h
  choose! A hA B hB hAB hhi hlo using htwo
  have hends : ∀ (F : Set E → E) (G : E → Set E), (∀ O ∈ P, F O ∈ E₀) →
      (∀ e ∈ E₀, Δ e ≠ 0 → G e ∈ P) → (∀ e ∈ E₀, Δ e ≠ 0 → ∀ O ∈ P, F O = e ↔ O = G e) →
      ∑ O ∈ P, Δ (F O) = ∑ e ∈ E₀, Δ e := by
    intro F G hF hG hFG
    rw [← Finset.sum_fiberwise_of_maps_to (g := F) (t := E₀) hF]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_congr rfl fun O hO => congrArg Δ (Finset.mem_filter.1 hO).2]
    by_cases hne : Δ e = 0
    · simp [hne]
    · have h1 : P.filter (fun O => F O = e) = {G e} := by
        ext O
        rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => (hFG e he hne O h.1).1 h.2,
          fun h => ⟨h ▸ hG e he hne, (hFG e he hne O (h ▸ hG e he hne)).2 h⟩⟩
      rw [h1, Finset.sum_singleton]
  let S₀ := (hfin t₀ (.inl rfl)).toFinset
  let S₁ := (hfin t₁ (.inr rfl)).toFinset
  rw [orientedFibreCount_eq_sum hray S₀ (fun _ => Set.Finite.mem_toFinset _)
      fun x hx h => hreg x hx (.inl h),
    orientedFibreCount_eq_sum hray S₁ (fun _ => Set.Finite.mem_toFinset _)
      fun x hx h => hreg x hx (.inr h),
    hpiece t₀ (.inl rfl) S₀ (fun _ => Set.Finite.mem_toFinset _),
    hpiece t₁ (.inr rfl) S₁ (fun _ => Set.Finite.mem_toFinset _)]
  have h := (hends hi A hhiE hA hhi).trans (hends lo B hloE hB hlo).symm
  simp only [Δ, Finset.sum_sub_distrib] at h ⊢
  linarith

end HigherBord

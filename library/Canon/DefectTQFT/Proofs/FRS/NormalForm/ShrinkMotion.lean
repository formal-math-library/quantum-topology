/-
The slide which squeezes one zone of a model, and the networks it is applied to.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Move
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.SlabLift
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.ZoneSqueeze
import Canon.Lemmas.DefectTQFT.FRS.Realisation.InRegion
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Region

/-!
# Squeezing a zone of a model

An isotopy of the world sheet which squeezes the zone of one bulk insertion is lifted to the low
heights.  It moves a network which stands in the zones to one which stands in the zones of the
model with that zone squeezed.

## Main definitions

* `DefectTQFT.FRS.Network.slabMotion`: the lifted isotopy as a motion of a network.
* `DefectTQFT.FRS.Model.IsTidy P K`: the ribbons off the slice stand in the zones, below the
  double, and those of the boundary fields in the collar.
* `DefectTQFT.FRS.Model.shrinkZone`: the model with one zone squeezed.
* `DefectTQFT.FRS.Model.IsShrinking`: the hypotheses on a squeeze of a zone and a network.

## Main results

* `DefectTQFT.FRS.Network.haveEqualVectors_slabMotion`: equal vectors.
* `DefectTQFT.FRS.Network.isInRegion_slabMotion`: the moved network stays in the region.
* `DefectTQFT.FRS.Model.IsShrinking.mem_trace_iff`: the points of the moved network.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

/-- An isotopy keeps every set which contains its support or misses it. -/
theorem Clasper.SupportedIsotopy.toFun_mem_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (ψ : Clasper.SupportedIsotopy I M) {S : Set M}
    (hS : ψ.support ⊆ S ∨ Disjoint ψ.support S) (s : ℝ) (x : M) : ψ.toFun s x ∈ S ↔ x ∈ S := by
  by_cases hx : x ∈ ψ.support
  · have hy := ψ.mapsTo_support s hx
    rcases hS with hS | hS
    · exact iff_of_true (hS hy) (hS hx)
    · exact iff_of_false (disjoint_left.1 hS hy) (disjoint_left.1 hS hx)
  · rw [ψ.fixed s x hx]

namespace DefectTQFT.FRS

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The isotopy `ψ` at the heights below `a`, cut off at the height `b`, as a motion of `N`. -/
def Network.slabMotion (N : Network X) (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) : N.Motion where
  toDiffeomorph := slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1
  base := ψ.diffeo 1
  preserves_base := X.orientation.preserves_of_diffeomorph_family ψ.diffeo ψ.contMDiff_toFun
    ψ.diffeo_zero 1
  slice _ _ _ := Eventually.of_forall fun x => by
    rw [slabLift_apply, _root_.one_mul]
    show (ψ.toFun (heightCutoff a b 0) x, (0 : ℝ)) = _
    rw [heightCutoff_of_abs_le ha.le hab (by simpa using ha.le)]
    rfl
  vertical c q _ := by
    rw [mfderiv_slabLift_one ψ (contDiff_heightCutoff a b)
      (p := (N.plaque c q, (0 : ℝ))) (heightCutoff_eventuallyEq ha.le hab (by simpa using ha))]
    exact Prod.ext (ContinuousLinearMap.map_zero _) rfl

/-- The points of the moved ribbons. -/
theorem Network.slabMotion_strand (N : Network X) (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (r : Fin N.graph.ribbons) (s : ℝ) :
    (N.slabMotion ψ ha hab).moved.strand r s =
      (ψ.toFun (heightCutoff a b (N.strand r s).2) (N.strand r s).1, (N.strand r s).2) := by
  show slabLift ψ _ (contDiff_heightCutoff a b) 1 (N.strand r s) = _
  rw [slabLift_apply, _root_.one_mul]

namespace Model

variable {D : Double X} (P : Model D)

/-- The ribbons off the slice stand over the insertions and in the zones, where they are below
the double, and those of the boundary fields stay outside the line of the module ribbons. -/
structure IsTidy (K : Network X) : Prop where
  slab : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (K.strand r s).2 ≠ 0 → (K.strand r s).1 ∉ range X.bulkPt →
    ∃ b, (K.strand r s).1 ∈ (P.zone b).openPart ∧
      ∀ y ∈ (P.zone b).carrier, (K.strand r s).2 ^ 2 < D.height y
  leg : ∀ b r, K.IsBoundaryLeg b r → ∀ s ∈ Icc (0 : ℝ) 1, P.depth (K.strand r s).1 < 1

/-- An insertion lies in its zone. -/
theorem bulkPt_mem_zone (b : X.Bulk) : X.bulkPt b ∈ (P.zone b).openPart :=
  P.zone_centre b ▸ (P.zone b).centrePt_mem_openPart

/-- A point in two zones shows that they are one. -/
theorem zone_eq_of_mem {b b' : X.Bulk} {x : X.carrier} (h : x ∈ (P.zone b).carrier)
    (h' : x ∈ (P.zone b').carrier) : b = b' := by
  by_contra hne
  exact disjoint_left.1 (P.zone_disjoint b b' hne) h h'

open Classical in
/-- The model with the zone of `b₀` squeezed by the factor `c`, and with another network giving
the fixed parts. -/
def shrinkZone (b₀ : X.Bulk) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (ref : Network X) : Model D :=
  { P with
    zone := Function.update P.zone b₀ ((P.zone b₀).shrink (c * (P.zone b₀).radius)
      (mul_pos hc (P.zone b₀).radius_pos)
      (mul_le_of_le_one_left (P.zone b₀).radius_pos.le hc1))
    zone_centre := fun b => by
      rcases eq_or_ne b b₀ with rfl | h
      · rw [Function.update_self]; exact P.zone_centre b
      · rw [Function.update_of_ne h]; exact P.zone_centre b
    zone_interior := fun b => by
      rcases eq_or_ne b b₀ with rfl | h
      · rw [Function.update_self]
        exact ((P.zone b).carrier_shrink_subset _ _).trans (P.zone_interior b)
      · rw [Function.update_of_ne h]; exact P.zone_interior b
    zone_disjoint := fun b b' hne => by
      have hsub : ∀ d, (Function.update P.zone b₀ ((P.zone b₀).shrink (c * (P.zone b₀).radius)
          (mul_pos hc (P.zone b₀).radius_pos)
          (mul_le_of_le_one_left (P.zone b₀).radius_pos.le hc1)) d).carrier ⊆
          (P.zone d).carrier := fun d => by
        rcases eq_or_ne d b₀ with rfl | h
        · rw [Function.update_self]; exact (P.zone d).carrier_shrink_subset _ _
        · rw [Function.update_of_ne h]
      exact (P.zone_disjoint b b' hne).mono (hsub b) (hsub b')
    push_zone := fun b x hx => by
      rcases eq_or_ne b b₀ with rfl | h
      · rw [Function.update_self] at hx
        exact P.push_zone b x ((P.zone b).carrier_shrink_subset _ _ hx)
      · rw [Function.update_of_ne h] at hx; exact P.push_zone b x hx
    ref := ref }

variable {b₀ : X.Bulk} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (ref : Network X)

theorem shrinkZone_zone_self :
    (P.shrinkZone b₀ c hc hc1 ref).zone b₀ = (P.zone b₀).shrink (c * (P.zone b₀).radius)
      (mul_pos hc (P.zone b₀).radius_pos)
      (mul_le_of_le_one_left (P.zone b₀).radius_pos.le hc1) := by
  classical
  exact Function.update_self (β := fun _ => Net.Disc X.carrier) b₀ _ P.zone

theorem shrinkZone_zone_of_ne {b : X.Bulk} (h : b ≠ b₀) :
    (P.shrinkZone b₀ c hc hc1 ref).zone b = P.zone b := by
  classical
  exact Function.update_of_ne h _ P.zone

theorem shrinkZone_carrier_subset (b : X.Bulk) :
    ((P.shrinkZone b₀ c hc hc1 ref).zone b).carrier ⊆ (P.zone b).carrier := by
  rcases eq_or_ne b b₀ with rfl | h
  · rw [P.shrinkZone_zone_self hc hc1 ref]
    exact (P.zone b).carrier_shrink_subset _ _
  · rw [P.shrinkZone_zone_of_ne hc hc1 ref h]

/-- The isotopy `ψ` squeezes the zone of `b₀` by the factor `c`; the network `K` stands in the
slab, and its ribbons which are to enter the squeezed zone are below the height `a`. -/
structure IsShrinking (K : Network X) (b₀ : X.Bulk) (c a b : ℝ)
    (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) : Prop where
  squeeze : Net.IsZoneSqueeze (P.zone b₀) c ψ
  push_eq : ∀ x ∈ ψ.support, P.push x = x
  deep : ∀ x ∈ ψ.support, 1 < P.depth x
  apart : ∀ d, d ≠ b₀ → Disjoint ψ.support (P.zone d).carrier
  height : ∀ x ∈ ψ.support, b ^ 2 < D.height x
  pos : 0 < a
  lt : a < b
  tidy : P.IsTidy K
  low : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (K.strand r s).2 ≠ 0 →
    (K.strand r s).1 ∈ (P.zone b₀).openPart →
      (K.strand r s).1 ∉ squeeze.zone.openPart → |(K.strand r s).2| < a

namespace IsShrinking

variable {P} {K : Network X} {b₀ : X.Bulk} {c a b : ℝ}
  {ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier} (h : P.IsShrinking K b₀ c a b ψ)

/-- The moved network. -/
def network : Network X :=
  (K.slabMotion ψ h.pos h.lt).moved

/-- The model with the zone squeezed. -/
def model (ref : Network X) : Model D :=
  P.shrinkZone b₀ c h.squeeze.pos h.squeeze.le_one ref

theorem network_strand (r : Fin K.graph.ribbons) (s : ℝ) :
    h.network.strand r s =
      (ψ.toFun (heightCutoff a b (K.strand r s).2) (K.strand r s).1, (K.strand r s).2) :=
  K.slabMotion_strand ψ h.pos h.lt r s

theorem network_plaque (d : Fin K.graph.coupons) (q : ℝ × ℝ) :
    h.network.plaque d q = ψ.toFun 1 (K.plaque d q) :=
  rfl

theorem zone_self (ref : Network X) : (h.model ref).zone b₀ = h.squeeze.zone :=
  P.shrinkZone_zone_self _ _ ref

theorem zone_of_ne (ref : Network X) {d : X.Bulk} (hd : d ≠ b₀) :
    (h.model ref).zone d = P.zone d :=
  P.shrinkZone_zone_of_ne _ _ ref hd

include h

/-- The pushed image of a set which contains or misses the support does so as well. -/
theorem push_image_invariant {S : Set X.carrier} (hS : ψ.support ⊆ S ∨ Disjoint ψ.support S) :
    ψ.support ⊆ P.push '' S ∨ Disjoint ψ.support (P.push '' S) := by
  refine hS.imp (fun hS x hx => ⟨x, hS hx, h.push_eq x hx⟩) fun hS => disjoint_left.2 ?_
  rintro x hx ⟨z, hz, e⟩
  obtain rfl := P.injective_push (e.trans (h.push_eq x hx).symm)
  exact disjoint_left.1 hS hx hz

/-- So does the region over it. -/
theorem reach_invariant {S : Set X.carrier} (hS : ψ.support ⊆ S ∨ Disjoint ψ.support S) :
    ψ.support ⊆ P.reach S ∨ Disjoint ψ.support (P.reach S) :=
  (h.push_image_invariant hS).imp (fun hS => hS.trans subset_union_left) fun hS =>
    hS.union_right (disjoint_left.2 fun x hx hx' => (h.deep x hx).not_gt hx'.2.1)

/-- Where the depth is at most `1` nothing moves. -/
theorem apply_of_depth_le (σ : ℝ) {x : X.carrier} (hx : P.depth x ≤ 1) : ψ.toFun σ x = x :=
  ψ.fixed σ x fun hs => (h.deep x hs).not_ge hx

/-- The predicates of depth below `1` are kept. -/
theorem depth_mem_iff {T : Set ℝ} (hT : Ioi 1 ⊆ T ∨ Disjoint (Ioi 1) T) (σ : ℝ) (x : X.carrier) :
    P.depth (ψ.toFun σ x) ∈ T ↔ P.depth x ∈ T :=
  ψ.toFun_mem_iff (S := P.depth ⁻¹' T) (hT.imp (fun hT y hy => hT (h.deep y hy))
    fun hT => disjoint_left.2 fun y hy hy' => disjoint_left.1 hT (h.deep y hy) hy') σ x

/-- Depths below `1` are kept. -/
theorem depth_lt_iff {e : ℝ} (he : e ≤ 1) (σ : ℝ) (x : X.carrier) :
    P.depth (ψ.toFun σ x) < e ↔ P.depth x < e :=
  h.depth_mem_iff (T := Iio e) (Or.inr (disjoint_left.2 fun _ ht ht' =>
    (he.trans_lt (mem_Ioi.1 ht)).not_gt ht')) σ x

/-- Points deeper than a depth up to `1` stay so. -/
theorem lt_depth_iff {e : ℝ} (he : e ≤ 1) (σ : ℝ) (x : X.carrier) :
    e < P.depth (ψ.toFun σ x) ↔ e < P.depth x :=
  h.depth_mem_iff (T := Ioi e) (Or.inl (Ioi_subset_Ioi he)) σ x

/-- The line of depth `1` is kept. -/
theorem depth_eq_one_iff (σ : ℝ) (x : X.carrier) :
    P.depth (ψ.toFun σ x) = 1 ↔ P.depth x = 1 :=
  h.depth_mem_iff (T := {1}) (Or.inr (by simp)) σ x

/-- A point goes into the open squeezed zone exactly from the open zone. -/
theorem apply_one_mem_zone_iff (x : X.carrier) :
    ψ.toFun 1 x ∈ h.squeeze.zone.openPart ↔ x ∈ (P.zone b₀).openPart :=
  ⟨h.squeeze.mem_openPart_of_apply_mem 1, h.squeeze.apply_one_mem_openPart⟩

/-- A moved ribbon is in the squeezed zone exactly where the ribbon was in the zone. -/
theorem strand_mem_zone_iff (r : Fin K.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ψ.toFun (heightCutoff a b (K.strand r s).2) (K.strand r s).1 ∈ h.squeeze.zone.openPart ↔
      (K.strand r s).1 ∈ (P.zone b₀).openPart := by
  refine ⟨h.squeeze.mem_openPart_of_apply_mem _, fun hy => ?_⟩
  by_cases hy' : (K.strand r s).1 ∈ h.squeeze.zone.openPart
  · exact h.squeeze.apply_mem_openPart _ hy'
  rw [heightCutoff_of_abs_le h.pos.le h.lt]
  · exact h.squeeze.apply_one_mem_openPart hy
  by_cases ht : (K.strand r s).2 = 0
  · simpa [ht] using h.pos.le
  · exact (h.low r s hs ht hy hy').le

/-- Outside the zone a ribbon moves as the slice does. -/
theorem strand_apply_eq (r : Fin K.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : (K.strand r s).1 ∉ (P.zone b₀).openPart) (σ : ℝ) :
    (K.strand r s).2 = 0 ∨ ψ.toFun σ (K.strand r s).1 = (K.strand r s).1 := by
  refine or_iff_not_imp_left.2 fun ht => ψ.fixed σ _ ?_
  obtain ⟨d, hd, hd'⟩ : ∃ d, d ≠ b₀ ∧ (K.strand r s).1 ∈ (P.zone d).openPart := by
    by_cases hb : (K.strand r s).1 ∈ range X.bulkPt
    · obtain ⟨d, hd⟩ := hb
      exact ⟨d, fun e => hy (hd ▸ e ▸ P.bulkPt_mem_zone d), hd ▸ P.bulkPt_mem_zone d⟩
    · obtain ⟨d, hd, -⟩ := h.tidy.slab r s hs ht hb
      exact ⟨d, fun e => hy (e ▸ hd), hd⟩
  exact disjoint_right.1 (h.apart d hd) ((P.zone d).openPart_subset_carrier hd')

/-- Outside the zone a moved ribbon is where the slice carries it. -/
theorem strand_outside (r : Fin K.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : (K.strand r s).1 ∉ (P.zone b₀).openPart) :
    (h.network.strand r s).1 = ψ.toFun 1 (K.strand r s).1 := by
  rw [h.network_strand]
  rcases h.strand_apply_eq r hs hy (heightCutoff a b (K.strand r s).2) with ht | e
  · rw [ht, heightCutoff_of_abs_le h.pos.le h.lt (by simpa using h.pos.le)]
  · show ψ.toFun _ _ = _
    rw [e]
    rcases h.strand_apply_eq r hs hy 1 with ht | e'
    · rw [ht, heightCutoff_of_abs_le h.pos.le h.lt (by simpa using h.pos.le)] at e
      exact e.symm
    · exact e'.symm

/-- **The points of the moved network** outside the squeezed zone. -/
theorem mem_trace_iff {x : X.carrier} (hx : x ∉ h.squeeze.zone.openPart) :
    x ∈ h.network.trace ↔ ψ.invFun 1 x ∈ K.trace := by
  simp only [Network.trace, mem_union, mem_iUnion, mem_image]
  constructor
  · rintro (⟨d, q, hq, rfl⟩ | ⟨r, s, hs, rfl⟩)
    · exact Or.inl ⟨d, q, hq, (ψ.left_inv 1 _).symm⟩
    · refine Or.inr ⟨r, s, hs, ?_⟩
      have hy : (K.strand r s).1 ∉ (P.zone b₀).openPart := fun hy =>
        hx (mem_of_eq_of_mem (congrArg Prod.fst (h.network_strand r s))
          ((h.strand_mem_zone_iff r hs).2 hy))
      rw [h.strand_outside r hs hy, ψ.left_inv]
  · rintro (⟨d, q, hq, e⟩ | ⟨r, s, hs, e⟩)
    · exact Or.inl ⟨d, q, hq, by rw [h.network_plaque, e, ψ.right_inv]⟩
    · refine Or.inr ⟨r, s, hs, ?_⟩
      have hy : (K.strand r s).1 ∉ (P.zone b₀).openPart := fun hy =>
        hx (ψ.right_inv 1 x ▸ e ▸ (h.apply_one_mem_zone_iff _).2 hy)
      rw [h.strand_outside r hs hy, e, ψ.right_inv]

/-- The zone lies in the support. -/
theorem zone_subset_support : (P.zone b₀).carrier ⊆ ψ.support := by
  obtain ⟨g, R, -, hR, -, hsupp, -⟩ := h.squeeze.radial
  rw [hsupp]
  exact fun x hx => ⟨(P.zone b₀).coord x, Metric.closedBall_subset_closedBall hR.le hx.2,
    (P.zone b₀).coord.left_inv (by rw [Net.Disc.coord_source]; exact hx.1)⟩

/-- Outside the support the points of the network stay. -/
theorem mem_trace_iff_of_notMem {x : X.carrier} (hx : x ∉ ψ.support) :
    x ∈ h.network.trace ↔ x ∈ K.trace := by
  rw [h.mem_trace_iff, ψ.inv_fixed 1 hx]
  exact fun hz => hx (h.zone_subset_support (h.squeeze.zone_carrier_subset
    (h.squeeze.zone.openPart_subset_carrier hz)))

/-- Membership in the union of the open zones goes over to the squeezed zones. -/
theorem mem_zones_iff (ref : Network X) {σ : ℝ} {x : X.carrier}
    (hx : ψ.toFun σ x ∈ h.squeeze.zone.openPart ↔ x ∈ (P.zone b₀).openPart) :
    ψ.toFun σ x ∈ ⋃ d, ((h.model ref).zone d).openPart ↔ x ∈ ⋃ d, (P.zone d).openPart := by
  simp only [mem_iUnion]
  refine exists_congr fun d => ?_
  rcases eq_or_ne d b₀ with rfl | hd
  · rw [h.zone_self]; exact hx
  · rw [h.zone_of_ne ref hd]
    exact ψ.toFun_mem_iff
      (Or.inr ((h.apart d hd).mono_right (P.zone d).openPart_subset_carrier)) σ x

/-- The same for the fixed part. -/
theorem mem_fixedPart_iff (ref : Network X) {σ : ℝ} {x : X.carrier}
    (hx : ψ.toFun σ x ∈ h.squeeze.zone.openPart ↔ x ∈ (P.zone b₀).openPart) :
    ψ.toFun σ x ∈ (h.model ref).fixedPart ↔ x ∈ P.fixedPart :=
  or_congr (h.depth_mem_iff (T := Iio (1 / 2 : ℝ)) (Or.inr (disjoint_left.2 fun t ht ht' => by
    linarith [mem_Ioi.1 ht, mem_Iio.1 ht'])) σ x) (h.mem_zones_iff ref hx)

/-- The moved network is tidy in the squeezed model. -/
theorem isTidy (ref : Network X) : (h.model ref).IsTidy h.network := by
  refine ⟨?_, fun d (r : Fin K.graph.ribbons) hr s hs => ?_⟩
  swap
  · show P.depth (h.network.strand r s).1 < 1
    rw [h.network_strand]
    exact (h.depth_lt_iff le_rfl _ _).2 (h.tidy.leg d r hr s hs)
  intro (r : Fin K.graph.ribbons) s hs ht hb
  rw [h.network_strand] at ht hb ⊢
  have hy : (K.strand r s).1 ∉ range X.bulkPt := by
    rintro ⟨d, hd⟩
    refine hb ⟨d, ?_⟩
    show X.bulkPt d = ψ.toFun _ _
    rw [← hd]
    rcases eq_or_ne d b₀ with rfl | hne
    · rw [← P.zone_centre d, h.squeeze.apply_centrePt]
    · rw [ψ.fixed _ _ (disjoint_right.1 (h.apart d hne)
        ((P.zone d).openPart_subset_carrier (P.bulkPt_mem_zone d)))]
  obtain ⟨d, hd, hd'⟩ := h.tidy.slab r s hs ht hy
  refine ⟨d, ?_, fun y hy' => hd' y (P.shrinkZone_carrier_subset _ _ ref d hy')⟩
  rcases eq_or_ne d b₀ with rfl | hne
  · rw [h.zone_self]; exact (h.strand_mem_zone_iff r hs).2 hd
  · rw [h.zone_of_ne ref hne]
    exact (ψ.toFun_mem_iff
      (Or.inr ((h.apart d hne).mono_right (P.zone d).openPart_subset_carrier)) _ _).2 hd

end IsShrinking

end Model

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **The slide keeps the vectors**, if the double is beyond the cut-off over the support. -/
theorem Network.haveEqualVectors_slabMotion (N : Network X)
    (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : ∀ x ∈ ψ.support, b ^ 2 < D.height x) :
    HaveEqualVectors Z.map Z.unit D N (N.slabMotion ψ ha hab).moved := by
  refine (N.slabMotion ψ ha hab).haveEqualVectors Z
    (preserves_slabLift ψ _ (contDiff_heightCutoff a b) _ 1) (fun p => ?_)
    fun s => slabLift_eq_self ψ _ (contDiff_heightCutoff a b) 1 ?_
  · show (slabLift ψ _ (contDiff_heightCutoff a b) 1 p).2 ^ 2 ≤
      D.height (slabLift ψ _ (contDiff_heightCutoff a b) 1 p).1 ↔ _
    by_cases hp : p.1 ∈ ψ.support ∧ |p.2| < b
    · have hlt : p.2 ^ 2 < b ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
      rw [slabLift_apply]
      exact iff_of_true (hlt.trans (hb _ (ψ.mapsTo_support _ hp.1))).le (hlt.trans (hb _ hp.1)).le
    · rw [slabLift_eq_self]
      rcases not_and_or.1 hp with h | h
      exacts [Or.inl h, Or.inr (heightCutoff_of_le_abs ha.le hab (not_lt.1 h))]
  · refine or_iff_not_imp_left.2 fun h => heightCutoff_of_le_abs ha.le hab ?_
    have hs : (D.incl s).2 ^ 2 = D.height (D.incl s).1 := D.range_incl.subset (mem_range_self s)
    nlinarith [hb _ (not_not.1 h), sq_abs (D.incl s).2, abs_nonneg (D.incl s).2]

/-- **The slide keeps the region**, if the double is beyond the cut-off over the support. -/
theorem Network.isInRegion_slabMotion {N : Network X} (hN : N.IsInRegion D)
    (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : ∀ x ∈ ψ.support, b ^ 2 < D.height x) : (N.slabMotion ψ ha hab).moved.IsInRegion D := by
  have key : ∀ r s, (N.slabMotion ψ ha hab).moved.strand r s = N.strand r s ∨
      (N.strand r s).2 ^ 2 < D.height (N.strand r s).1 ∧
        ((N.slabMotion ψ ha hab).moved.strand r s).2 ^ 2 <
          D.height ((N.slabMotion ψ ha hab).moved.strand r s).1 := fun r s => by
    rw [N.slabMotion_strand ψ ha hab r s]
    by_cases hx : (N.strand r s).1 ∈ ψ.support
    · rcases lt_or_ge |(N.strand r s).2| b with hlt | hle
      · have h : (N.strand r s).2 ^ 2 < b ^ 2 := by
          nlinarith [sq_abs (N.strand r s).2, abs_nonneg (N.strand r s).2]
        exact Or.inr ⟨h.trans (hb _ hx), h.trans (hb _ (ψ.mapsTo_support _ hx))⟩
      · left
        rw [heightCutoff_of_le_abs ha.le hab hle]
        exact Prod.ext (Diffeomorph.ext_iff.1 ψ.diffeo_zero (N.strand r s).1) rfl
    · exact Or.inl (Prod.ext (ψ.fixed _ _ hx) rfl)
  refine ⟨fun (r : Fin N.graph.ribbons) s hs => ?_, fun e he => ?_⟩
  · rcases key r s with h | h
    exacts [by rw [h]; exact hN.inner r s hs, h.2]
  · rcases key e.1 (RibbonGraphB.level e.2) with h | h
    exacts [by rw [h]; exact hN.free_end e he, absurd (hN.free_end e he) h.1.ne]

end DefectTQFT.FRS

end

/-
Common markers and depths for two traces of bad patterns in general position.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Chords
import Canon.Bridge.Proofs.EquivariantSphere.CrossingFills
import Canon.Bridge.Proofs.EquivariantSphere.Straighten
import Canon.Bridge.Proofs.EquivariantSphere.TraceArcs
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Common markers and depths

Two placed bad patterns without a common place have straight traces which meet only where chords
cross inside triangles, two chords once at most.  Near such a point the traces are two lines of the
plane of the triangle.  With markers off both traces and one order on the regions of both, the
fills form a crossing pair.

## Main results

* `EquivariantSphere.eq_of_isCrossing`: two chords cross once at most.
* `EquivariantSphere.exists_crossAt`: a common point is a crossing.
* `EquivariantSphere.exists_isCrossingPair`: the crossing pair.
-/

open Set Metric Topology

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {T : Set (Finset V)} {K L : TetraComplex V}
  {P : K.Pattern} {Q : L.Pattern} {u v : Finset V × ℤ → ℝ} {F : Finset V}
  {x z y : Finset V × ℤ} {p p' : V → ℝ}

/-- A place in a triangle on the line of a chord of a pattern without returns is one of the
ends. -/
theorem eq_zero_or_eq_one_of_place_eq (hu : IsPlacing P u) (hv : IsPlacing Q v)
    (hnQ : HasNoReturn Q) (hz : Q.IsIncidence F z) (hy : y ∈ P.pts) {c : ℝ}
    (h : ∀ w ∈ F, place u y w = (1 - c) * place v z w + c * place v (Q.partner F z) w) :
    c = 0 ∨ c = 1 := by
  have hz' := hz.partner
  have hne : z.1 ≠ (Q.partner F z).1 := (hnQ.partner_fst_ne hz).symm
  have h2 : z.1.card = 2 := Q.card_fst hz.2.1
  have h2' : (Q.partner F z).1.card = 2 := Q.card_fst hz'.2.1
  obtain ⟨i, hi, hiz⟩ := Finset.not_subset.1 fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [h2, h2'])).symm
  obtain ⟨j, hj, hjz⟩ := Finset.not_subset.1 fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [h2, h2']))
  have hpos : ∀ {w}, w ∈ Q.pts → ∀ {a}, a ∈ w.1 → 0 < place v w a := fun {w} hw {a} ha =>
    ((place_mem_cell hv hw).2.1 a).lt_of_ne fun e => (place_eq_zero_iff hv hw).1 e.symm ha
  have hY := (place_mem_cell hu hy).2.1
  have hc0 : 0 ≤ c := by
    have := h i (hz'.2.2 hi)
    rw [(place_eq_zero_iff hv hz.2.1).2 hiz, mul_zero, zero_add] at this
    nlinarith [hY i, hpos hz'.2.1 hi]
  have hc1 : c ≤ 1 := by
    have := h j (hz.2.2 hj)
    rw [(place_eq_zero_iff hv hz'.2.1).2 hjz, mul_zero, add_zero] at this
    nlinarith [hY j, hpos hz.2.1 hj]
  by_contra hc
  rw [not_or] at hc
  have hlt0 : 0 < c := hc0.lt_of_ne' hc.1
  have hlt1 : 0 < 1 - c := sub_pos.2 (hc1.lt_of_ne hc.2)
  obtain ⟨k, hk, hky⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show y.1.card < F.card by rw [P.card_fst hy, card_of_mem_triangles hz.1]; norm_num)
  have hun : F = z.1 ∪ (Q.partner F z).1 := by
    refine (Finset.eq_of_subset_of_card_le (Finset.union_subset hz.2.2 hz'.2.2) ?_).symm
    rw [card_of_mem_triangles hz.1, Nat.succ_le_iff, ← h2]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset Finset.subset_union_left).2
      ⟨i, Finset.mem_union_right _ hi, hiz⟩)
  have := h k hk
  rw [(place_eq_zero_iff hu hy).2 hky] at this
  have h0 := (place_mem_cell hv hz.2.1).2.1 k
  have h1 := (place_mem_cell hv hz'.2.1).2.1 k
  rcases Finset.mem_union.1 (hun ▸ hk) with hkz | hkz
  · nlinarith [mul_pos hlt1 (hpos hz.2.1 hkz), mul_nonneg hlt0.le h1]
  · nlinarith [mul_pos hlt0 (hpos hz'.2.1 hkz), mul_nonneg hlt1.le h0]

/-- Without common places no end of a chord is on the line of a chord of the other pattern. -/
theorem notMem_line (hu : IsPlacing P u) (hv : IsPlacing Q v) (hnQ : HasNoReturn Q)
    (hno : ∀ x ∈ P.pts, ∀ z ∈ Q.pts, place u x ≠ place v z) (hx : P.IsIncidence F x)
    (hz : Q.IsIncidence F z) {c : ℝ}
    (h : ∀ w ∈ F, place u x w = (1 - c) * place v z w + c * place v (Q.partner F z) w) :
    False := by
  have off : ∀ {R : Finset V × ℤ} {r : Finset V × ℤ → ℝ}, R.1 ⊆ F → ∀ {w}, w ∉ F →
      place r R w = 0 := fun {R r} hR {w} hw => location_of_notMem _ fun hm => hw (hR hm)
  rcases eq_zero_or_eq_one_of_place_eq hu hv hnQ hz hx.2.1 h with rfl | rfl
  · refine hno x hx.2.1 z hz.2.1 (funext fun w => ?_)
    by_cases hw : w ∈ F
    · simpa using h w hw
    · rw [off hx.2.2 hw, off hz.2.2 hw]
  · refine hno x hx.2.1 _ hz.partner.2.1 (funext fun w => ?_)
    by_cases hw : w ∈ F
    · simpa using h w hw
    · rw [off hx.2.2 hw, off hz.partner.2.2 hw]

/-- **Two chords cross once at most.** -/
theorem eq_of_isCrossing (hu : IsPlacing P u) (hv : IsPlacing Q v) (hnQ : HasNoReturn Q)
    (hno : ∀ x ∈ P.pts, ∀ z ∈ Q.pts, place u x ≠ place v z) (hp : CrossAt P u Q v F x z p)
    (hp' : CrossAt P u Q v F x z p') {w : V} (hw : w ∈ F) : p w = p' w := by
  obtain ⟨hx, hz, ⟨a, -, -, ea⟩, b, -, -, eb⟩ := hp
  obtain ⟨-, -, ⟨a', -, -, ea'⟩, b', -, -, eb'⟩ := hp'
  rcases eq_or_ne a a' with rfl | hne
  · rw [ea w hw, ea' w hw]
  refine (notMem_line hu hv hnQ hno hx hz (c := (a' * b - a * b') / (a' - a)) fun w hw => ?_).elim
  have h0 : a' - a ≠ 0 := sub_ne_zero.2 hne.symm
  field_simp
  linear_combination a' * (eb w hw - ea w hw) - a * (eb' w hw - ea' w hw)

/-- The directions of crossing chords are independent. -/
theorem CrossAt.eq_zero_of_combination (hp : CrossAt P u Q v F x z p) (hu : IsPlacing P u)
    (hv : IsPlacing Q v) (hnQ : HasNoReturn Q)
    (hno : ∀ x ∈ P.pts, ∀ z ∈ Q.pts, place u x ≠ place v z) {α β : ℝ}
    (h : ∀ w ∈ F, α * (place v (Q.partner F z) w - place v z w) +
      β * (place u (P.partner F x) w - place u x w) = 0) : α = 0 ∧ β = 0 := by
  obtain ⟨hx, hz, ⟨a, -, -, ea⟩, b, -, -, eb⟩ := hp
  obtain rfl : β = 0 := by_contra fun hβ => by
    refine notMem_line hu hv hnQ hno hx hz (c := b + a * α / β) fun w hw => ?_
    field_simp
    linear_combination β * (eb w hw) - β * (ea w hw) - a * h w hw
  refine ⟨by_contra fun hα => ?_, rfl⟩
  have hz' := hz.partner
  obtain ⟨i, hi, hiz⟩ := Finset.not_subset.1 fun hsub => hnQ.partner_fst_ne hz
    (Finset.eq_of_subset_of_card_le hsub (by rw [Q.card_fst hz.2.1, Q.card_fst hz'.2.1]))
  have := h i (hz'.2.2 hi)
  rw [zero_mul, add_zero, (place_eq_zero_iff hv hz.2.1).2 hiz, sub_zero] at this
  exact (place_eq_zero_iff hv hz'.2.1).1 ((mul_eq_zero.1 this).resolve_left hα) hi

/-- A point of the straight trace off the other places of a pattern is inside one chord. -/
theorem exists_chord_of_mem (hu : IsPlacing P u) (hnP : HasNoReturn P) (hp : p ∈ chordSet P u)
    (hend : ∀ x ∈ P.pts, p ≠ place u x) :
    ∃ F x, P.IsIncidence F x ∧ (∀ w, p w ≠ 0 ↔ w ∈ F) ∧ ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∀ w, p w = (1 - a) * place u x w + a * place u (P.partner F x) w := by
  obtain ⟨F, x, hx, hp⟩ := mem_chordSet_iff.1 hp
  refine ⟨F, x, hx, ?_⟩
  exact (mem_chord_cases hu hnP hx hp).resolve_left fun h =>
    h.elim (hend x hx.2.1) (hend _ hx.partner.2.1)

/-- The common points of two traces in general position are off the edges. -/
theorem disjoint_inter_skeleton (hR : Realises T P u (chordSet P u))
    (hR' : Realises T Q v (chordSet Q v))
    (hno : ∀ x ∈ P.pts, ∀ z ∈ Q.pts, place u x ≠ place v z) :
    Disjoint (chordSet P u ∩ chordSet Q v) (skeleton T 2) :=
  disjoint_left.2 fun w hw hw2 => by
    obtain ⟨x, hx, rfl⟩ := hR.edge_points.le ⟨hw.1, hw2⟩
    obtain ⟨z, hz, he⟩ := hR'.edge_points.le ⟨hw.2, hw2⟩
    exact hno x hx z hz he.symm

/-- **A common point is a crossing.** -/
theorem exists_crossAt (hu : IsPlacing P u) (hv : IsPlacing Q v) (hnP : HasNoReturn P)
    (hnQ : HasNoReturn Q) (hR : Realises T P u (chordSet P u))
    (hR' : Realises T Q v (chordSet Q v))
    (hno : ∀ x ∈ P.pts, ∀ z ∈ Q.pts, place u x ≠ place v z)
    (hp : p ∈ chordSet P u ∩ chordSet Q v) :
    ∃ F x z, CrossAt P u Q v F x z p ∧ ∀ w, p w ≠ 0 ↔ w ∈ F := by
  have hp2 := disjoint_left.1 (disjoint_inter_skeleton hR hR' hno) hp
  obtain ⟨F, x, hx, hF, a, ha₀, ha₁, ea⟩ := exists_chord_of_mem hu hnP hp.1
    fun x hx e => hp2 (e ▸ (hR.edge_points.ge (mem_image_of_mem _ hx)).2)
  obtain ⟨G, z, hz, hG, b, hb₀, hb₁, eb⟩ := exists_chord_of_mem hv hnQ hp.2
    fun z hz e => hp2 (e ▸ (hR'.edge_points.ge (mem_image_of_mem _ hz)).2)
  obtain rfl : F = G := Finset.ext fun w => (hF w).symm.trans (hG w)
  exact ⟨F, x, z, ⟨hx, hz, ⟨a, ha₀, ha₁, fun w _ => ea w⟩, b, hb₀, hb₁, fun w _ => eb w⟩, hF⟩

/-- Near a point inside a triangle a straight trace with a bad fill is one chord. -/
theorem exists_nhds_eq_segment (hT : IsManifoldComplex T) (hu : IsPlacing P u)
    (hfull : IsFull T P) (hτ : IsTrace T (chordSet P u))
    (hb : HasBadFill T (chordSet P u)) (hx : P.IsIncidence F x)
    (hp : p ∈ segment ℝ (place u x) (place u (P.partner F x))) (hsupp : ∀ w, p w ≠ 0 ↔ w ∈ F) :
    ∃ U : Set (V → ℝ), IsOpen U ∧ p ∈ U ∧ ∀ w ∈ U,
      w ∈ chordSet P u ↔ w ∈ segment ℝ (place u x) (place u (P.partner F x)) := by
  let seg : Finset V × Finset V × ℤ → Set (V → ℝ) := fun i =>
    segment ℝ (place u i.2) (place u (P.partner i.1 i.2))
  have hsub : ∀ {G y}, P.IsIncidence G y → seg (G, y) ⊆ chordSet P u ∩ cell G :=
    fun {G y} hy => fun w hw => ⟨mem_iUnion₂.2 ⟨(G, y), Pattern.mem_incidences.2 hy, hw⟩,
      (convex_cell G).segment_subset (cell_mono hy.2.2 (place_mem_cell hu hy.2.1))
        (cell_mono hy.partner.2.2 (place_mem_cell hu hy.partner.2.1)) hw⟩
  have hF3 := card_of_mem_triangles hx.1
  obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hx.1
  -- one chord only passes through the point
  have hone : ∀ {G y}, P.IsIncidence G y → p ∈ seg (G, y) → seg (G, y) = seg (F, x) := by
    intro G y hy hpy
    obtain rfl : F = G := Finset.eq_of_subset_of_card_le
      (fun w hw => by_contra fun h => (hsupp w).2 hw ((hsub hy hpy).2.1 w h))
      (by rw [hF3, card_of_mem_triangles hy.1])
    obtain ⟨γ, -, -, hγ, -, hrim⟩ :=
      hτ.isArcPiece_component hT hb hF3 ⟨s, hfull.subset s hs, hFs⟩ (hsub hx hp)
    have hends : ∀ {y' e}, P.IsIncidence F y' → p ∈ seg (F, y') →
        place u e ∈ seg (F, y') → P.IsIncidence F e → place u e ∈ ({γ 0, γ 1} : Set (V → ℝ)) := by
      intro y' e hy' hpy' hmem hi
      obtain ⟨t, ht, hte⟩ := hγ.ge ((convex_segment _ _).isPreconnected.subset_connectedComponentIn
        hpy' (hsub hy') hmem)
      rcases (hrim t ht).1 (hte ▸ place_mem_rim hu hi.2.1 hi.2.2 (by omega)) with rfl | rfl
      exacts [Or.inl hte.symm, Or.inr hte.symm]
    have h₁ := hends hx hp (left_mem_segment ℝ _ _) hx
    have h₂ := hends hx hp (right_mem_segment ℝ _ _) hx.partner
    have h₃ := hends hy hpy (left_mem_segment ℝ _ _) hy
    simp only [mem_insert_iff, mem_singleton_iff] at h₁ h₂ h₃
    have hne : place u x ≠ place u (P.partner F x) := fun e =>
      hx.partner_ne (injOn_place hu hx.partner.2.1 hx.2.1 e.symm)
    rcases (show place u y = place u x ∨ place u y = place u (P.partner F x) by
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;>
        simp_all) with e | e
    · obtain rfl := injOn_place hu hy.2.1 hx.2.1 e
      rfl
    · obtain rfl := injOn_place hu hy.2.1 hx.partner.2.1 e
      simp only [seg, hx.partner_partner, segment_symm]
  classical
  set others := ⋃ i ∈ P.incidences.filter (seg · ≠ seg (F, x)), seg i with hothers
  have hcl : IsClosed others := isClosed_biUnion_finset fun i _ => by
    simp only [seg, segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  refine ⟨othersᶜ, hcl.isOpen_compl, fun h => ?_, fun w hw => ⟨fun h => ?_, fun h => (hsub hx h).1⟩⟩
  · obtain ⟨⟨G, y⟩, hi, hpy⟩ := mem_iUnion₂.1 h
    obtain ⟨hi, hne⟩ := Finset.mem_filter.1 hi
    exact hne (hone (Pattern.mem_incidences.1 hi) hpy)
  · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 h
    by_contra hn
    exact hw (mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, fun e => hn (e.le hwi)⟩, hwi⟩)

/-- Coordinates on a rim in which two crossing chords are the axes. -/
theorem exists_crossing_chart {s : Finset V} (hFs : F ⊆ s) (hs : s.card = 4)
    (hu : IsPlacing P u) (hv : IsPlacing Q v) (hnQ : HasNoReturn Q)
    (hno : ∀ x ∈ P.pts, ∀ z ∈ Q.pts, place u x ≠ place v z) (hc : CrossAt P u Q v F x z p)
    (hsupp : ∀ w, p w ≠ 0 ↔ w ∈ F) (hp : p ∈ cell s) {U : Set (V → ℝ)} (hU : IsOpen U)
    (hpU : p ∈ U) :
    ∃ g : ℝ × ℝ → rim s, IsOpenEmbedding g ∧ (g 0 : V → ℝ) = p ∧ ∀ r,
      (g r : V → ℝ) ∈ U ∧
      ((g r : V → ℝ) ∈ segment ℝ (place u x) (place u (P.partner F x)) ↔ r.1 = 0) ∧
      ((g r : V → ℝ) ∈ segment ℝ (place v z) (place v (Q.partner F z)) ↔ r.2 = 0) := by
  have hind := @CrossAt.eq_zero_of_combination V _ K L P Q u v F x z p hc hu hv hnQ hno
  obtain ⟨hx, hz, ⟨a, ha₀, ha₁, ea⟩, b, hb₀, hb₁, eb⟩ := hc
  have hF3 := card_of_mem_triangles hx.1
  set X := place u x with hX
  set X' := place u (P.partner F x)
  set Z := place v z with hZ
  set Z' := place v (Q.partner F z)
  have hXc : X ∈ cell F ∧ X' ∈ cell F := ⟨cell_mono hx.2.2 (place_mem_cell hu hx.2.1),
    cell_mono hx.partner.2.2 (place_mem_cell hu hx.partner.2.1)⟩
  have hZc : Z ∈ cell F ∧ Z' ∈ cell F := ⟨cell_mono hz.2.2 (place_mem_cell hv hz.2.1),
    cell_mono hz.partner.2.2 (place_mem_cell hv hz.partner.2.1)⟩
  have hp0 : ∀ w ∉ F, p w = 0 := fun w hw => by_contra fun h => hw ((hsupp w).1 h)
  have hpF : p ∈ cell F := mem_cell_of_subset hp hFs hp0
  have heP : ∀ w, p w = (1 - a) * X w + a * X' w := fun w => by
    by_cases hw : w ∈ F
    · exact ea w hw
    · simp [hp0 w hw, hXc.1.1 w hw, hXc.2.1 w hw]
  have heQ : ∀ w, p w = (1 - b) * Z w + b * Z' w := fun w => by
    by_cases hw : w ∈ F
    · exact eb w hw
    · simp [hp0 w hw, hZc.1.1 w hw, hZc.2.1 w hw]
  let plane : ℝ × ℝ → V → ℝ := fun r => p + r.1 • (Z' - Z) + r.2 • (X' - X)
  have hplane : ∀ r w, plane r w = p w + r.1 * (Z' w - Z w) + r.2 * (X' w - X w) := fun r w => by
    simp [plane]
  have hoff : ∀ r, ∀ w ∉ F, plane r w = 0 := fun r w hw => by
    simp [hplane, hp0 w hw, hXc.1.1 w hw, hXc.2.1 w hw, hZc.1.1 w hw, hZc.2.1 w hw]
  have hsum : ∀ r, ∑ w ∈ F, plane r w = 1 := fun r => by
    simp [hplane, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hpF.2.2,
      hXc.1.2.2, hXc.2.2.2, hZc.1.2.2, hZc.2.2.2]
  obtain ⟨i, j, k, hij, hik, hjk, hijk⟩ := Finset.card_eq_three.1 hF3
  have hthree : ∀ {f f' : V → ℝ}, ∑ w ∈ F, f w = ∑ w ∈ F, f' w → f i = f' i → f j = f' j →
      ∀ w ∈ F, f w = f' w := fun {f f'} hs' hi hj w hw => by
    subst hijk
    simp [hij, hik, hjk, hi, hj] at hs'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  let M : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    ((Z' i - Z i) • LinearMap.fst ℝ ℝ ℝ + (X' i - X i) • LinearMap.snd ℝ ℝ ℝ).prod
      ((Z' j - Z j) • LinearMap.fst ℝ ℝ ℝ + (X' j - X j) • LinearMap.snd ℝ ℝ ℝ)
  have hM : ∀ r, M r = (plane r i - p i, plane r j - p j) := fun r => by
    simp [M, hplane]
    constructor <;> ring
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    rw [hM, Prod.mk_eq_zero, sub_eq_zero, sub_eq_zero] at hr
    have he := hthree ((hsum r).trans hpF.2.2.symm) hr.1 hr.2
    obtain ⟨h₁, h₂⟩ := hind (α := r.1) (β := r.2) fun w hw => by
      have := he w hw
      rw [hplane] at this
      linarith
    exact Prod.ext h₁ h₂
  let N : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofBijective M
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv
  have hN : ∀ r, N r = M r := fun r => rfl
  let π : rim s → ℝ × ℝ := fun w => N.symm ((w : V → ℝ) i - p i, (w : V → ℝ) j - p j)
  have hπ : Continuous π := N.symm.continuous.comp
    ((((continuous_apply i).comp continuous_subtype_val).sub continuous_const).prodMk
      (((continuous_apply j).comp continuous_subtype_val).sub continuous_const))
  have hcont : Continuous plane := by fun_prop
  -- the open set of parameters
  let O : Set (ℝ × ℝ) := {r | (∀ w ∈ F, 0 < plane r w) ∧ plane r ∈ U ∧
    a + r.2 ∈ Ioo (0 : ℝ) 1 ∧ b + r.1 ∈ Ioo (0 : ℝ) 1}
  have hO : IsOpen O := by
    have hFo : IsOpen (⋂ w ∈ F, {f : V → ℝ | 0 < f w}) :=
      isOpen_biInter_finset fun w _ => isOpen_lt continuous_const (continuous_apply w)
    have := ((hFo.inter hU).preimage hcont).inter
      (((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage (continuous_const.add continuous_snd :
        Continuous fun r : ℝ × ℝ => a + r.2)).inter
      ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage (continuous_const.add continuous_fst :
        Continuous fun r : ℝ × ℝ => b + r.1)))
    convert this using 1
    ext r
    simp [O, and_assoc]
  have hO0 : (0 : ℝ × ℝ) ∈ O := by
    refine ⟨fun w hw => ?_, by simpa [plane] using hpU, by simp [ha₀, ha₁], by simp [hb₀, hb₁]⟩
    rw [hplane]
    simpa using ((hpF.2.1 w).lt_of_ne' ((hsupp w).2 hw))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO 0 hO0
  obtain ⟨σ, hσ, hσm, hσ0, hσb⟩ := exists_shrink_line hδ
  have hin : ∀ r, Prod.map σ σ r ∈ O := fun r => hball (by simp [Prod.norm_def, hσb])
  have hrim : ∀ r, plane (Prod.map σ σ r) ∈ rim s := fun r => by
    have hcell : plane (Prod.map σ σ r) ∈ cell F := ⟨hoff _, fun w => by
      by_cases hw : w ∈ F
      · exact ((hin r).1 w hw).le
      · rw [hoff _ w hw], hsum _⟩
    obtain ⟨l, hl, hlF⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show F.card < s.card by omega)
    exact ⟨cell_mono hFs hcell, l, hl, hoff _ l hlF⟩
  let g : ℝ × ℝ → rim s := fun r => ⟨_, hrim r⟩
  have hπg : π ∘ g = Prod.map σ σ := funext fun r => by
    show N.symm _ = _
    rw [ContinuousLinearEquiv.symm_apply_eq, hN, hM]
  have hbox : IsOpenEmbedding (Prod.map σ σ) := hσ.prodMap hσ
  have hgc : Continuous g := (hcont.comp hbox.continuous).subtype_mk hrim
  have hrange : range g =
      {w : rim s | ∀ l ∈ F, 0 < (w : V → ℝ) l} ∩ π ⁻¹' range (Prod.map σ σ) := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨r, rfl⟩
      exact ⟨(hin r).1, r, (congrFun hπg r).symm⟩
    · obtain ⟨hpos, r, hr⟩ := hw
      obtain ⟨hwc, l, hl, hwl⟩ := w.2
      have hlF : l ∉ F := fun h => (hpos l h).ne' hwl
      have hins : insert l F = s := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hl hFs) (by rw [Finset.card_insert_of_notMem hlF, hF3, hs])
      have hw0 : ∀ m ∉ F, (w : V → ℝ) m = 0 := fun m hm => by
        by_cases hms : m ∈ s
        · rw [← hins, Finset.mem_insert] at hms
          rcases hms with rfl | hms
          exacts [hwl, absurd hms hm]
        · exact hwc.1 m hms
      have hwF : (w : V → ℝ) ∈ cell F := mem_cell_of_subset hwc hFs hw0
      have hri : M (Prod.map σ σ r) = ((w : V → ℝ) i - p i, (w : V → ℝ) j - p j) := by
        rw [← hN, hr]
        exact N.apply_symm_apply _
      rw [hM, Prod.mk.injEq, sub_left_inj, sub_left_inj] at hri
      refine ⟨r, Subtype.ext (funext fun m => ?_)⟩
      show plane (Prod.map σ σ r) m = _
      by_cases hm : m ∈ F
      · exact hthree ((hsum _).trans hwF.2.2.symm) hri.1 hri.2 m hm
      · rw [hoff _ m hm, hw0 m hm]
  have hg : IsOpenEmbedding g := by
    refine ⟨IsEmbedding.of_comp hgc hπ (hπg ▸ hbox.isEmbedding), ?_⟩
    rw [hrange]
    refine IsOpen.inter ?_ (hbox.isOpen_range.preimage hπ)
    simp only [ofPred_forall]
    exact isOpen_biInter_finset fun l _ =>
      isOpen_lt continuous_const ((continuous_apply l).comp continuous_subtype_val)
  have hσz : ∀ {t : ℝ}, σ t = 0 ↔ t = 0 := fun {t} =>
    ⟨fun e => hσm.injective (e.trans hσ0.symm), fun e => e ▸ hσ0⟩
  refine ⟨g, hg, by simp [g, plane, Prod.map, hσ0], fun r => ⟨(hin r).2.1, ?_, ?_⟩⟩
  all_goals obtain ⟨-, -, hA, hB⟩ := hin r
  all_goals simp only [Prod.map] at hA hB
  all_goals show plane (σ r.1, σ r.2) ∈ _ ↔ _
  all_goals rw [segment_eq_image, mem_image, ← hσz]
  all_goals constructor
  · rintro ⟨c, -, hc⟩
    refine (hind (α := σ r.1) (β := σ r.2 - (c - a)) fun w _ => ?_).1
    have := congrFun hc w
    simp only [hplane, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination -this - heP w
  · intro h
    refine ⟨a + σ r.2, ⟨hA.1.le, hA.2.le⟩, funext fun w => ?_⟩
    simp only [hplane, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, heP w]
    ring
  · rintro ⟨c, -, hc⟩
    refine (hind (α := σ r.1 - (c - b)) (β := σ r.2) fun w _ => ?_).2
    have := congrFun hc w
    simp only [hplane, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination -this - heQ w
  · intro h
    refine ⟨b + σ r.1, ⟨hB.1.le, hB.2.le⟩, funext fun w => ?_⟩
    simp only [hplane, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, heQ w]
    ring

/-- **Two bad patterns in general position make a crossing pair**, and their traces have finitely
many common points. -/
theorem exists_isCrossingPair (hT : IsManifoldComplex T) (hP : IsBadPattern T K P)
    (hQ : IsBadPattern T L Q) (hu : IsPlacing P u) (hv : IsPlacing Q v) (hnP : HasNoReturn P)
    (hnQ : HasNoReturn Q) (hno : ∀ x ∈ P.pts, ∀ z ∈ Q.pts, place u x ≠ place v z) :
    (chordSet P u ∩ chordSet Q v).Finite ∧
      ∃ q r r', IsCrossingPair T (chordSet P u) (chordSet Q v) q r r' := by
  classical
  obtain ⟨hτ, hR, hb⟩ := hP.hasBadFill_chordSet hT hnP hu
  obtain ⟨hτ', hR', hb'⟩ := hQ.hasBadFill_chordSet hT hnQ hv
  set τ := chordSet P u
  set τ' := chordSet Q v
  have hcross : ∀ {w}, w ∈ τ ∩ τ' →
      ∃ F x z, CrossAt P u Q v F x z w ∧ ∀ l, w l ≠ 0 ↔ l ∈ F := fun {w} =>
    exists_crossAt hu hv hnP hnQ hR hR' hno
  have hfin : (τ ∩ τ').Finite := by
    refine (P.incidences.finite_toSet.biUnion fun i _ => Q.incidences.finite_toSet.biUnion
      fun j _ => (Set.Subsingleton.finite ?_ :
        {w : V → ℝ | CrossAt P u Q v i.1 i.2 j.2 w ∧ ∀ l ∉ i.1, w l = 0}.Finite)).subset ?_
    · rintro w ⟨hw, hw0⟩ w' ⟨hw', hw0'⟩
      funext l
      by_cases hl : l ∈ i.1
      · exact eq_of_isCrossing hu hv hnQ hno hw hw' hl
      · rw [hw0 l hl, hw0' l hl]
    · intro w hw
      obtain ⟨F, x, z, hc, hsupp⟩ := hcross hw
      exact mem_biUnion (x := (F, x)) (Pattern.mem_incidences.2 hc.1)
        (mem_biUnion (x := (F, z)) (Pattern.mem_incidences.2 hc.2.1)
          ⟨hc, fun l hl => by_contra fun h => hl ((hsupp l).1 h)⟩)
  refine ⟨hfin, ?_⟩
  have hm : ∀ s, ∃ q : V → ℝ, s ∈ T → q ∈ rim s \ (τ ∪ τ') := fun s => by
    by_cases hs : s ∈ T
    · obtain ⟨q, hq⟩ := exists_notMem_rim hT hs (A := τ ∪ τ')
        (union_inter_distrib_right τ τ' _ ▸
          hτ.finite_edge_points.union hτ'.finite_edge_points)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose q hq using hm
  let curves : Finset V → Set (Bool × Set (V → ℝ)) := fun s =>
    Prod.mk false '' {c | ∃ x ∈ τ ∩ rim s, curveAt τ s x = c} ∪
      Prod.mk true '' {c | ∃ x ∈ τ' ∩ rim s, curveAt τ' s x = c}
  have hr : ∀ s, ∃ r : Bool × Set (V → ℝ) → ℝ, s ∈ T → (∀ c, r c ∈ Ioo (0 : ℝ) 1) ∧
      InjOn r (curves s) ∧ ∀ c ∈ curves s, ∀ d ∈ curves s,
        region s c.2 (q s) ⊂ region s d.2 (q s) → r d < r c := fun s => by
    by_cases hs : s ∈ T
    · obtain ⟨r, hr⟩ := exists_depth (((hτ.finite_curves hT hs).image _).union
        ((hτ'.finite_curves hT hs).image _) : (curves s).Finite) fun c => region s c.2 (q s)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose r hr using hr
  have hmem : ∀ {s x}, x ∈ τ ∩ rim s → (false, curveAt τ s x) ∈ curves s :=
    fun {s x} hx => Or.inl ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hmem' : ∀ {s x}, x ∈ τ' ∩ rim s → (true, curveAt τ' s x) ∈ curves s :=
    fun {s x} hx => Or.inr ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hlt : ∀ {σ σ' : Set (V → ℝ)}, IsTrace T σ → IsTrace T σ' → ∀ {s}, s ∈ T →
      q s ∈ rim s \ σ → q s ∈ rim s \ σ' → ∀ {x y}, y ∈ σ' ∩ rim s →
        Disjoint (curveAt σ s x) (curveAt σ' s y) →
        (curveAt σ s x ∩ region s (curveAt σ' s y) (q s)).Nonempty →
          region s (curveAt σ s x) (q s) ⊂ region s (curveAt σ' s y) (q s) := by
    intro σ σ' hσ hσ' s hs hqσ hqσ' x y hy hdisj ⟨w, hw, hwr⟩
    exact region_ssubset (hT.card_eq s hs) isPreconnected_connectedComponentIn
      isPreconnected_connectedComponentIn
      (isClosed_curveAt (hσ.isCompact.isClosed.inter (isCompact_rim s).isClosed) x)
      (isClosed_curveAt (hσ'.isCompact.isClosed.inter (isCompact_rim s).isClosed) y)
      (fun w hw => (curveAt_subset _ _ _ hw).2) (fun w hw => (curveAt_subset _ _ _ hw).2) hdisj
      ⟨y, mem_curveAt hy⟩ hqσ.1 (fun h => hqσ.2 (curveAt_subset _ _ _ h).1)
      (fun h => hqσ'.2 (curveAt_subset _ _ _ h).1) hw hwr
  have hqτ : ∀ s ∈ T, q s ∈ rim s \ τ := fun s hs =>
    ⟨(hq s hs).1, fun h => (hq s hs).2 (Or.inl h)⟩
  have hqτ' : ∀ s ∈ T, q s ∈ rim s \ τ' := fun s hs =>
    ⟨(hq s hs).1, fun h => (hq s hs).2 (Or.inr h)⟩
  refine ⟨q, fun s c => r s (false, c), fun s c => r s (true, c), ?_⟩
  refine
    { isTrace := hτ
      isTrace' := hτ'
      data := ⟨hqτ, fun s hs x _ => (hr s hs).1 _,
        fun s hs x hx y hy => (hr s hs).2.2 _ (hmem hx) _ (hmem hy)⟩
      data' := ⟨hqτ', fun s hs x _ => (hr s hs).1 _,
        fun s hs x hx y hy => (hr s hs).2.2 _ (hmem' hx) _ (hmem' hy)⟩
      avoid_edges := disjoint_inter_skeleton hR hR' hno
      chart := ?_
      depth_ne := fun s hs x hx y hy h =>
        Bool.false_ne_true (congrArg Prod.fst ((hr s hs).2.1 (hmem hx) (hmem' hy) h))
      depth_lt_of_disjoint := fun s hs x hx y hy hdis hn => (hr s hs).2.2 _ (hmem hx) _ (hmem' hy)
        (hlt hτ hτ' hs (hqτ s hs) (hqτ' s hs) hy hdis hn)
      depth_lt_of_disjoint' := fun s hs x hx y hy hdis hn => (hr s hs).2.2 _ (hmem' hy) _ (hmem hx)
        (hlt hτ' hτ hs (hqτ' s hs) (hqτ s hs) hx hdis.symm hn) }
  intro s hs w hw
  obtain ⟨F, x, z, hc, hsupp⟩ := hcross hw.1
  have hFs : F ⊆ s := fun l hl => by_contra fun h => (hsupp l).2 hl (hw.2.1.1 l h)
  have hseg : ∀ {A B : V → ℝ} {c : ℝ}, 0 < c → c < 1 → A ∈ cell F → B ∈ cell F →
      (∀ l ∈ F, w l = (1 - c) * A l + c * B l) → w ∈ segment ℝ A B := by
    intro A B c h₀ h₁ hA hB e
    rw [segment_eq_image]
    refine ⟨c, ⟨h₀.le, h₁.le⟩, funext fun l => ?_⟩
    by_cases hl : l ∈ F
    · simp [e l hl]
    · simp [hA.1 l hl, hB.1 l hl, not_not.1 (mt (hsupp l).1 hl)]
  obtain ⟨hx, hz, ⟨a, ha₀, ha₁, ea⟩, b, hb₀, hb₁, eb⟩ := id hc
  obtain ⟨U, hU, hwU, hUτ⟩ := exists_nhds_eq_segment hT hu hP.1 hτ hb hx
    (hseg ha₀ ha₁ (cell_mono hx.2.2 (place_mem_cell hu hx.2.1))
      (cell_mono hx.partner.2.2 (place_mem_cell hu hx.partner.2.1)) ea) hsupp
  obtain ⟨U', hU', hwU', hUτ'⟩ := exists_nhds_eq_segment hT hv hQ.1 hτ' hb' hz
    (hseg hb₀ hb₁ (cell_mono hz.2.2 (place_mem_cell hv hz.2.1))
      (cell_mono hz.partner.2.2 (place_mem_cell hv hz.partner.2.1)) eb) hsupp
  obtain ⟨g, hg, hg0, hax⟩ := exists_crossing_chart hFs (hT.card_eq s hs) hu hv hnQ hno hc hsupp
    hw.2.1 (hU.inter hU') ⟨hwU, hwU'⟩
  exact ⟨g, hg, hg0, fun t => (hUτ _ (hax t).1.1).trans (hax t).2.1,
    fun t => (hUτ' _ (hax t).1.2).trans (hax t).2.2⟩

end EquivariantSphere

end

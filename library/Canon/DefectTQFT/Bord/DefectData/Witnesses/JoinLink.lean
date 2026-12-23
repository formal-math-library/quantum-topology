import Canon.DefectTQFT.Bord.DefectData.Witnesses.JoinCongruence
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Models

/-!
# The sphere in a join

The join of a plain sphere with a decorated sphere determines the class of the decorated sphere: it
is the link of a top simplex of the plain sphere, in every subdivision of the join.

* `DefectTQFT.DefectDataSanity.faceLink`: the link of a simplex.
* `DefectTQFT.DefectDataSanity.equivalent_faceLink`: the link of a top simplex of the plain sphere.
* `DefectTQFT.DefectDataSanity.equivalent_of_joinSphere`: spheres with isomorphic joins are
  isomorphic.
-/

noncomputable section

open Finset Filter Topology

universe u

namespace DefectTQFT.DefectDataSanity

open StratifiedComplex

variable {n c d : ℕ} {L : Fin (n + 1) → Type u} {x : Σ i, L i} {o : ℤˣ}

/-- The link of the simplex `r`, with orientations relative to that of `r`. -/
def faceLink (R : StratifiedComplex L c) (r : Finset ℕ) (hr : r.card + c = d) :
    StratifiedComplex L d where
  label u := if u = ∅ ∨ ¬Disjoint u r then none else R.label (u ∪ r)
  label_empty := by simp
  finite_faces := by
    refine (R.vertexFinset.powerset.finite_toSet).subset fun u hu => ?_
    simp only [Set.mem_ofPred_eq] at hu
    split_ifs at hu with h
    · simp at hu
    · simpa using subset_union_left.trans (subset_vertexFinset hu)
  isSome_of_subset s t hs hts ht := by
    split_ifs at hs with h
    · simp at hs
    · rw [not_or, not_not] at h
      rw [if_neg (not_or.2 ⟨ht.ne_empty, not_not.2 (h.2.mono_left hts)⟩)]
      exact R.isSome_of_subset hs (union_subset_union_left hts) (ht.mono subset_union_left)
  card_le u y hy := by
    split_ifs at hy with h
    rw [not_or, not_not] at h
    have := R.card_le hy
    rw [card_union_of_disjoint h.2] at this
    omega
  orient := topOrient (fun u => if u = ∅ ∨ ¬Disjoint u r then none else R.label (u ∪ r)) d
    fun u => -R.orient r * R.orient (u ∪ r) * shuffleSign u r
  orient_eq_one := topOrient_eq_one _ _ _

section

variable {R : StratifiedComplex L c} {r : Finset ℕ} {hr : r.card + c = d} {u : Finset ℕ}

theorem mem_faces_faceLink :
    u ∈ (faceLink R r hr).faces ↔ u ≠ ∅ ∧ Disjoint u r ∧ u ∪ r ∈ R.faces := by
  change ((if u = ∅ ∨ ¬Disjoint u r then none else R.label (u ∪ r)).isSome : Prop) ↔ _
  split_ifs with h
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    tauto
  · rw [not_or, not_not] at h
    exact ⟨fun h' => ⟨h.1, h.2, h'⟩, fun h' => h'.2.2⟩

theorem label_faceLink (hu : u ∈ (faceLink R r hr).faces) :
    (faceLink R r hr).label u = R.label (u ∪ r) := by
  obtain ⟨h1, h2, -⟩ := mem_faces_faceLink.1 hu
  exact if_neg (not_or.2 ⟨h1, not_not.2 h2⟩)

theorem orient_faceLink (hu : (faceLink R r hr).IsTop u) :
    (faceLink R r hr).orient u = -R.orient r * R.orient (u ∪ r) * shuffleSign u r :=
  if_pos hu

theorem isTop_faceLink (hu : (faceLink R r hr).IsTop u) : Disjoint u r ∧ R.IsTop (u ∪ r) := by
  have h := (mem_faces_faceLink.1 hu.mem_faces).2.1
  obtain ⟨y, hy, hc⟩ := id hu
  exact ⟨h, y, (label_faceLink hu.mem_faces).symm.trans hy, by
    rw [card_union_of_disjoint h]; omega⟩

end

/-- The total weight of the coordinates in the sphere `S` of a join. -/
def sphereWeight (S : StratifiedComplex L (x.1 + 1)) (w : ℕ → ℝ) : ℝ :=
  ∑ k ∈ S.vertexFinset, w (2 * k + 1)

/-- The radial projection of the places `g` to the sphere `S` of a join. -/
def spherePlace (S : StratifiedComplex L (x.1 + 1)) (g : ℕ → ℕ → ℝ) (a k : ℕ) : ℝ :=
  (sphereWeight S (g a))⁻¹ * g a (2 * k + 1)

theorem mem_vertexFinset_of_odd {S : StratifiedComplex L (x.1 + 1)} {k : ℕ}
    (hk : 2 * k + 1 ∈ (joinSphere c x o S).vertexFinset) : k ∈ S.vertexFinset := by
  obtain ⟨-, -, -, h⟩ := mem_faces_joinSphere.1 (mem_vertexFinset.1 hk)
  have : oddPart {2 * k + 1} = {k} := by ext; simp [mem_oddPart]
  rw [this] at h
  exact mem_vertexFinset.2 (h.resolve_left (singleton_ne_empty k))

/-- The weights in the two spheres of a join add up. -/
theorem sum_eq_add_sphereWeight {S : StratifiedComplex L (x.1 + 1)} {w : ℕ → ℝ}
    (hw : ∀ l ∉ (joinSphere c x o S).vertexFinset, w l = 0) :
    ∑ l ∈ (joinSphere c x o S).vertexFinset, w l =
      ∑ l ∈ (joinSphere c x o S).vertexFinset.filter (· % 2 = 0), w l + sphereWeight S w := by
  rw [← sum_filter_add_sum_filter_not _ (· % 2 = 0), sphereWeight]
  congr 1
  rw [← sum_image (f := w) (g := (2 * · + 1)) fun a _ b _ h => by simpa using h]
  refine sum_subset (fun l hl => ?_) fun l hl hl' => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hl
    obtain ⟨k, rfl⟩ : ∃ k, l = 2 * k + 1 := ⟨l / 2, by omega⟩
    exact mem_image_of_mem (2 * · + 1) (mem_vertexFinset_of_odd h1)
  · refine hw l fun hlJ => hl' (mem_filter.2 ⟨hlJ, ?_⟩)
    obtain ⟨k, -, rfl⟩ := mem_image.1 hl
    omega

section Join

variable {S : StratifiedComplex L (x.1 + 1)} {P : StratifiedComplex L c} {g : ℕ → ℕ → ℝ}
  {h : P.Space ≃ₜ (joinSphere c x o S).Space}
  (H : IsLinearChart P (joinSphere c x o S) g h) {r : Finset ℕ} (hr : P.label r = some x)
  (hrc : r.card + c = x.1 + 1)
include H hr hrc

/-- A top simplex of the plain sphere lies in one of the same dimension. -/
theorem imageSimplex_plain : oddPart (imageSimplex (joinSphere c x o S) g r) = ∅ ∧
    (imageSimplex (joinSphere c x o S) g r).card = r.card ∧
    (joinSphere c x o S).label (imageSimplex (joinSphere c x o S) g r) = some x := by
  have hfx := H.label_imageSimplex hr
  refine ⟨?_, ?_, hfx⟩
  · obtain ⟨-, -, -, h | ⟨h1, h2⟩⟩ := label_joinSphere_eq hfx
    · exact h.1
    · have h3 := S.card_le h2
      have := card_pos.2 (nonempty_iff_ne_empty.2 h1)
      omega
  · have h1 := H.card_le_imageSimplex (r := r) (mem_faces.2 (by rw [hr]; rfl))
    have h2 := (joinSphere c x o S).card_le hfx
    omega

theorem even_of_mem_imageSimplex {l : ℕ} (hl : l ∈ imageSimplex (joinSphere c x o S) g r) :
    l % 2 = 0 := by
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · omega
  · have := mem_oddPart.2 hl
    simp [(imageSimplex_plain H hr hrc).1] at this

/-- The places of the vertices of a top simplex of the plain sphere span its coordinates. -/
theorem exists_combination {y : ℕ → ℝ}
    (hy : ∀ l ∉ imageSimplex (joinSphere c x o S) g r, y l = 0) :
    ∃ β : ℕ → ℝ, y = ∑ i ∈ r, β i • g i := by
  have hrf : r ∈ P.faces := mem_faces.2 (by rw [hr]; rfl)
  have hfc := (imageSimplex_plain H hr hrc).2.1
  have hgr : ∀ j, ∀ l ∉ imageSimplex (joinSphere c x o S) g r, g (r.orderEmbOfFin rfl j) l = 0 :=
    fun j l hl => H.apply_eq_zero hrf (orderEmbOfFin_mem r rfl j) hl
  obtain ⟨w, hw⟩ := (Matrix.vecMul_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
      (frameDet_ne_zero hfc hgr (H.linearIndependent hrf rfl)))))
    fun j => y ((imageSimplex (joinSphere c x o S) g r).orderEmbOfFin hfc j)
  let μ : ℕ → ℝ := fun i => ∑ j, if r.orderEmbOfFin rfl j = i then w j else 0
  have hμ : ∀ j, μ (r.orderEmbOfFin rfl j) = w j := fun j => by
    simp [μ, (r.orderEmbOfFin rfl).injective.eq_iff]
  refine ⟨μ, funext fun l => ?_⟩
  have hsum : (∑ i ∈ r, μ i • g i) l = ∑ j, w j * g (r.orderEmbOfFin rfl j) l := by
    conv_lhs => rw [← map_orderEmbOfFin_univ r rfl, sum_map]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RelEmbedding.coe_toEmbedding, hμ]
  rw [hsum]
  by_cases hl : l ∈ imageSimplex (joinSphere c x o S) g r
  · obtain ⟨j, rfl⟩ : ∃ j, (imageSimplex (joinSphere c x o S) g r).orderEmbOfFin hfc j = l :=
      Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hl)
    exact (congrFun hw j).symm
  · rw [hy l hl, sum_eq_zero fun j _ => by rw [hgr j l hl, mul_zero]]

/-- The places of the vertices of the link lie over the other sphere. -/
theorem place_of_link {a : ℕ} (har : a ∉ r) (hins : insert a r ∈ P.faces) :
    (∀ l, l % 2 = 0 → l ∉ imageSimplex (joinSphere c x o S) g r → g a l = 0) ∧
      0 < sphereWeight S (g a) := by
  obtain ⟨hfO, hfc, hfx⟩ := imageSimplex_plain H hr hrc
  set f := imageSimplex (joinSphere c x o S) g r with hf
  set F := imageSimplex (joinSphere c x o S) g (insert a r) with hF
  have hfF : f ⊆ F := biUnion_subset_biUnion_of_subset_left _ (subset_insert a r)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hins
  obtain ⟨-, hFE, -⟩ := label_joinSphere_eq (H.label_imageSimplex hy)
  have hE : evenPart f = evenPart F := by
    refine eq_of_subset_of_card_le (fun e he => mem_evenPart.2 (hfF (mem_evenPart.1 he))) ?_
    have h1 : (evenPart F).card < _ := card_lt_card hFE
    have h2 := card_parts f
    rw [card_range] at h1
    rw [hfO, card_empty] at h2
    omega
  have heven : ∀ l, l % 2 = 0 → l ∉ f → g a l = 0 := fun l hl hlf =>
    H.apply_eq_zero hins (mem_insert_self a r) fun hlF => hlf (by
      obtain ⟨e, rfl⟩ : ∃ e, l = 2 * e := ⟨l / 2, by omega⟩
      exact mem_evenPart.1 (hE ▸ mem_evenPart.2 hlF))
  have hpt := H.mem_points (mem_vertices_of_mem hins (mem_insert_self a r))
  refine ⟨heven, (sum_nonneg fun k _ => hpt.1 _).lt_of_ne' fun h0 => ?_⟩
  obtain ⟨β, hβ⟩ := exists_combination H hr hrc (y := g a) fun l hl => by
    rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
    · exact heven _ (by omega) hl
    · by_contra hk
      exact hk ((sum_eq_zero_iff_of_nonneg fun k _ => hpt.1 _).1 h0 k
        (mem_vertexFinset_of_odd (by_contra fun h => hk (hpt.2.1 _ h))))
  have e := H.eq_zero_of_sum_smul hins (a := Function.update β a (-1)) (by
    rw [sum_insert har, Function.update_self, sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (fun h' : i = a => har (h' ▸ hi))], neg_one_smul, ← hβ]
    abel) a (mem_insert_self a r)
  simp at e

/-- The same for the vertices of a simplex of the link. -/
theorem place_of_mem {u : Finset ℕ} (hu : u ∈ (faceLink P r hrc).faces) {a : ℕ} (ha : a ∈ u) :
    (∀ l, l % 2 = 0 → l ∉ imageSimplex (joinSphere c x o S) g r → g a l = 0) ∧
      0 < sphereWeight S (g a) := by
  obtain ⟨-, hd, hur⟩ := mem_faces_faceLink.1 hu
  exact place_of_link H hr hrc (disjoint_left.1 hd ha) (P.isSome_of_subset hur
    (insert_subset (mem_union_left _ ha) subset_union_right) (insert_nonempty _ _))

omit H hr in
theorem evalAt_spherePlace (z : (faceLink P r hrc).Space) (k : ℕ) :
    evalAt (faceLink P r hrc) (spherePlace S g) z k = ∑ a ∈ (faceLink P r hrc).support z.1,
      z.1 a / sphereWeight S (g a) * g a (2 * k + 1) := by
  rw [evalAt_eq_sum _ _ z (subset_vertexFinset z.2.2.2.1) subset_rfl, Finset.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, spherePlace]
  ring

theorem sum_evalAt_spherePlace (z : (faceLink P r hrc).Space) :
    ∑ k ∈ S.vertexFinset, evalAt (faceLink P r hrc) (spherePlace S g) z k = 1 := by
  simp only [evalAt_spherePlace]
  rw [sum_comm, ← sum_eq_one _ z (subset_vertexFinset z.2.2.2.1) subset_rfl]
  refine sum_congr rfl fun a ha => ?_
  rw [← mul_sum]
  exact div_mul_cancel₀ _ (place_of_mem H hr hrc z.2.2.2.1 ha).2.ne'

/-- A point of the link, moved towards a point `p` of the simplex. -/
theorem eventually_lift {p : P.Space} (hp : P.support p.1 = r) (z : (faceLink P r hrc).Space) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ y : P.Space,
      P.support y.1 = (faceLink P r hrc).support z.1 ∪ r ∧
      (∀ a ∉ r, y.1 a = t * (z.1 a / sphereWeight S (g a))) ∧
      (∀ e, (h y).1 (2 * e) = (1 - t) * (h p).1 (2 * e)) ∧
      ∀ k, (h y).1 (2 * k + 1) = t * evalAt (faceLink P r hrc) (spherePlace S g) z k := by
  have hrf : r ∈ P.faces := mem_faces.2 (by rw [hr]; rfl)
  set u := (faceLink P r hrc).support z.1 with hudef
  have hu : u ∈ (faceLink P r hrc).faces := z.2.2.2.1
  obtain ⟨-, hud, hur⟩ := mem_faces_faceLink.1 hu
  have hω : ∀ a ∈ u, 0 < sphereWeight S (g a) := fun a ha => (place_of_mem H hr hrc hu ha).2
  let q : ℕ → ℝ := fun l => if l % 2 = 0 then ∑ a ∈ u, z.1 a / sphereWeight S (g a) * g a l else 0
  obtain ⟨β, hβ⟩ := exists_combination H hr hrc (y := q) fun l hl => by
    simp only [q]
    split_ifs with h
    · exact sum_eq_zero fun a ha => by
        rw [(place_of_mem H hr hrc hu ha).1 l h hl, mul_zero]
    · rfl
  have hpv : ∀ l, (h p).1 l = ∑ i ∈ r, p.1 i * g i l := fun l => by
    rw [H.eval, evalAt_eq_sum P g p (subset_vertexFinset hrf) hp.le, Finset.sum_apply]
    rfl
  have hpo : ∀ k, (h p).1 (2 * k + 1) = 0 := fun k => by
    refine eq_zero_of_support_subset (s := imageSimplex (joinSphere c x o S) g r) _
      (by rw [H.support_apply, hp]) fun hk => ?_
    have := even_of_mem_imageSimplex H hr hrc hk
    omega
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ r, 0 < (1 - t) * p.1 i - t * β i := by
    refine (eventually_all_finset r).2 fun i hi => ?_
    have h1 : Tendsto (fun t : ℝ => (1 - t) * p.1 i - t * β i) (𝓝 0) (𝓝 (p.1 i)) := by
      have := (show Continuous fun t : ℝ => (1 - t) * p.1 i - t * β i by fun_prop).tendsto 0
      simpa using this
    exact (h1.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds
      ((p.2.1 i).lt_of_ne' ((ne_zero_iff_mem_support p i).2 (hp ▸ hi))))
  filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  let y : ℕ → ℝ := fun v =>
    if v ∈ r then (1 - t) * p.1 v - t * β v else t * (z.1 v / sphereWeight S (g v))
  have hyr : ∀ i ∈ r, y i = (1 - t) * p.1 i - t * β i := fun i hi => if_pos hi
  have hyu : ∀ a ∉ r, y a = t * (z.1 a / sphereWeight S (g a)) := fun a ha => if_neg ha
  have hvec : ∀ l, ∑ v ∈ u ∪ r, y v * g v l = (1 - t) * (h p).1 l - t * q l +
      t * ∑ a ∈ u, z.1 a / sphereWeight S (g a) * g a l := fun l => by
    have hq := congrFun hβ l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hq
    rw [sum_union hud, sum_congr rfl fun a ha => by
      rw [hyu a (disjoint_left.1 hud ha)], sum_congr (s₁ := r) rfl fun i hi => by rw [hyr i hi],
      hpv, hq, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, add_comm]
    congr 1 <;> exact sum_congr rfl fun i _ => by ring
  have hvece : ∀ e, ∑ v ∈ u ∪ r, y v * g v (2 * e) = (1 - t) * (h p).1 (2 * e) := fun e => by
    rw [hvec, show q (2 * e) = _ from if_pos (by omega)]
    ring
  have hveco : ∀ k, ∑ v ∈ u ∪ r, y v * g v (2 * k + 1) =
      t * evalAt (faceLink P r hrc) (spherePlace S g) z k := fun k => by
    rw [hvec, show q (2 * k + 1) = 0 from if_neg (by omega), hpo, evalAt_spherePlace]
    ring
  have hpts : ∀ v ∈ u ∪ r, g v ∈ (joinSphere c x o S).points := fun v hv =>
    H.mem_points (mem_vertices_of_mem hur hv)
  have hysum : ∑ v ∈ u ∪ r, y v = 1 := by
    have h1 := sum_eq_add_sphereWeight (w := fun l => ∑ v ∈ u ∪ r, y v * g v l) fun l hl =>
      sum_eq_zero fun v hv => by rw [(hpts v hv).2.1 l hl, mul_zero]
    have h2 := sum_eq_add_sphereWeight (h p).2.2.1
    rw [sphereWeight, sum_eq_zero fun k _ => hpo k, add_zero, (h p).2.2.2.2] at h2
    rw [sum_comm, sum_congr (s₁ := u ∪ r) rfl fun v hv => by
      rw [← mul_sum, (hpts v hv).2.2.2, mul_one]] at h1
    have h3 : ∑ l ∈ (joinSphere c x o S).vertexFinset.filter (· % 2 = 0), ∑ v ∈ u ∪ r, y v * g v l =
        (1 - t) * ∑ l ∈ (joinSphere c x o S).vertexFinset.filter (· % 2 = 0), (h p).1 l := by
      rw [mul_sum]
      refine sum_congr rfl fun l hl => ?_
      obtain ⟨e, rfl⟩ : ∃ e, l = 2 * e := ⟨l / 2, by have := (mem_filter.1 hl).2; omega⟩
      exact hvece e
    have h4 : sphereWeight S (fun l => ∑ v ∈ u ∪ r, y v * g v l) = t := by
      rw [sphereWeight, ← mul_one t, ← sum_evalAt_spherePlace H hr hrc z, mul_sum]
      exact sum_congr rfl fun k _ => hveco k
    rw [h1, h3, h4, ← h2]
    ring
  have hypos : ∀ v ∈ u ∪ r, 0 < y v := fun v hv => by
    rcases mem_union.1 hv with hv | hv
    · rw [hyu v (disjoint_left.1 hud hv)]
      exact mul_pos ht0 (div_pos ((z.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support z v).2 hv))
        (hω v hv))
    · rw [hyr v hv]
      exact ht v hv
  have hyout : ∀ v ∉ u ∪ r, y v = 0 := fun v hv => by
    rw [mem_union, not_or] at hv
    rw [hyu v hv.2, eq_zero_of_support_subset z hudef.ge hv.1, zero_div, mul_zero]
  have hymem : y ∈ P.points := mem_points_of_mem_faces hur (fun v => by
    by_cases hv : v ∈ u ∪ r
    exacts [(hypos v hv).le, (hyout v hv).ge]) hyout hysum
  have hysupp : P.support y = u ∪ r := by
    ext v
    rw [← ne_zero_iff_mem_support ⟨y, hymem⟩]
    exact ⟨fun h => by_contra fun hv => h (hyout v hv), fun hv => (hypos v hv).ne'⟩
  have hval : ∀ l, (h ⟨y, hymem⟩).1 l = ∑ v ∈ u ∪ r, y v * g v l := fun l => by
    have h1 := evalAt_eq_sum P g ⟨y, hymem⟩ (subset_vertexFinset hur) hysupp.le
    rw [H.eval, h1, Finset.sum_apply]
    rfl
  exact ⟨⟨y, hymem⟩, hysupp, hyu, fun e => (hval _).trans (hvece e),
    fun k => (hval _).trans (hveco k)⟩

/-- Every point of the other sphere comes from the link. -/
theorem exists_evalAt_eq (b : S.Space) :
    ∃ z : (faceLink P r hrc).Space, evalAt (faceLink P r hrc) (spherePlace S g) z = b.1 := by
  have hrf : r ∈ P.faces := mem_faces.2 (by rw [hr]; rfl)
  obtain ⟨p, hp⟩ := exists_support_eq hrf
  obtain ⟨hfO, hfc, hfx⟩ := imageSimplex_plain H hr hrc
  have hpf := H.support_apply p
  rw [hp] at hpf
  set f := imageSimplex (joinSphere c x o S) g r with hf
  obtain ⟨hf0, hfE, hc, -⟩ := label_joinSphere_eq hfx
  set B := S.support b.1 with hB
  have hBf : B ∈ S.faces := b.2.2.2.1
  set T := f ∪ B.image (2 * · + 1) with hT
  have hfm : ∀ l ∈ f, l % 2 = 0 := fun l hl => even_of_mem_imageSimplex H hr hrc hl
  have hTe : evenPart T = evenPart f := by
    ext v; simp [hT, mem_evenPart]
    omega
  have hTo : oddPart T = B := by
    ext v
    have : 2 * v + 1 ∉ f := fun h => by have := hfm _ h; omega
    simp [hT, mem_oddPart, this]
  have hTf : T ∈ (joinSphere c x o S).faces := mem_faces_joinSphere.2
    ⟨((nonempty_iff_ne_empty.2 hf0).mono subset_union_left).ne_empty, hTe ▸ hfE, hc,
      .inr (hTo ▸ hBf)⟩
  let γ : ℝ → ℕ → ℝ := fun t l => if l % 2 = 0 then (1 - t) * (h p).1 l else t * b.1 (l / 2)
  have hγ : Continuous γ := continuous_pi fun l => by
    by_cases hl : l % 2 = 0 <;> simp only [γ, hl, if_true, if_false] <;> fun_prop
  have hγe : ∀ t e, γ t (2 * e) = (1 - t) * (h p).1 (2 * e) := fun t e => if_pos (by omega)
  have hγo : ∀ t k, γ t (2 * k + 1) = t * b.1 k := fun t k => by
    simp [γ, Nat.add_mod, show (2 * k + 1) / 2 = k by omega]
  have hpo : ∀ k, (h p).1 (2 * k + 1) = 0 := fun k =>
    eq_zero_of_support_subset _ hpf.le fun hk => by have := hfm _ hk; omega
  have hγ0 : γ 0 = (h p).1 := funext fun l => by
    rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
    · rw [hγe, sub_zero, one_mul]
    · rw [hγo, zero_mul, hpo]
  have hγmem : ∀ t : ℝ, 0 < t → t < 1 → γ t ∈ (joinSphere c x o S).points := fun t ht0 ht1 => by
    refine mem_points_of_mem_faces hTf (fun l => ?_) (fun l hl => ?_) ?_
    · simp only [γ]
      split_ifs
      exacts [mul_nonneg (by linarith) ((h p).2.1 l), mul_nonneg ht0.le (b.2.1 _)]
    · rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
      · rw [hγe, eq_zero_of_support_subset (h p) hpf.le fun h => hl (mem_union_left _ h), mul_zero]
      · rw [hγo, eq_zero_of_support_subset b hB.ge fun h => hl (mem_union_right _
          (mem_image_of_mem (2 * · + 1) h)), mul_zero]
    · rw [hT, sum_union (disjoint_left.2 fun l hl hl' => by
        obtain ⟨k, -, rfl⟩ := mem_image.1 hl'
        have := hfm _ hl
        omega), sum_image fun a _ b _ h => by simpa using h, sum_congr rfl fun k _ => hγo t k,
        ← mul_sum, sum_eq_one S b (subset_vertexFinset hBf) hB.ge,
        sum_congr (g := fun l => (1 - t) * (h p).1 l) rfl fun l hl => if_pos (hfm l hl), ← mul_sum,
        sum_eq_one _ (h p) (subset_vertexFinset (mem_faces.2 (by rw [hfx]; rfl))) hpf.le]
      ring
  -- near `p` the preimages have all vertices of `r`
  have hU : IsOpen {q : (joinSphere c x o S).Space | ∀ i ∈ r, (h.symm q).1 i ≠ 0} := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun i _ => isOpen_ne_fun (((continuous_apply i).comp
      continuous_subtype_val).comp h.symm.continuous) continuous_const
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ O := by
    refine (hγ.tendsto 0).mono_left nhdsWithin_le_nhds (hO.mem_nhds ?_)
    rw [hγ0]
    refine (Set.ext_iff.1 hOU (h p)).2 fun i hi => ?_
    rw [h.symm_apply_apply]
    exact (ne_zero_iff_mem_support p i).2 (hp ▸ hi)
  obtain ⟨t, htO, ht0, ht1⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  set y := h.symm ⟨γ t, hγmem t ht0 ht1⟩ with hy
  have hyr : r ⊆ P.support y.1 := fun i hi => (ne_zero_iff_mem_support y i).1
    ((Set.ext_iff.1 hOU ⟨γ t, hγmem t ht0 ht1⟩).1 htO i hi)
  have hyv : ∀ l, ∑ v ∈ P.support y.1, y.1 v * g v l = γ t l := fun l => by
    have h1 := evalAt_eq_sum P g y (subset_vertexFinset y.2.2.2.1) subset_rfl
    have h2 := H.eval y
    rw [h1, hy, h.apply_symm_apply] at h2
    rw [show γ t l = _ from congrFun h2 l, Finset.sum_apply]
    rfl
  set u := P.support y.1 \ r with hu
  have hur : u ∪ r = P.support y.1 := sdiff_union_of_subset hyr
  have hud : Disjoint u r := sdiff_disjoint
  have hodd : ∀ k, ∑ v ∈ u, y.1 v * g v (2 * k + 1) = t * b.1 k := fun k => by
    rw [← hγo, ← hyv, ← hur, sum_union hud, sum_eq_zero (s := r) fun i hi => by
      rw [H.apply_eq_zero hrf hi fun hk => by have := hfm _ hk; omega, mul_zero], add_zero]
  have hune : u ≠ ∅ := fun h0 => by
    have h1 : ∀ k, b.1 k = 0 := fun k => by
      have := hodd k
      rw [h0, sum_empty] at this
      exact (mul_eq_zero.1 this.symm).resolve_left ht0.ne'
    have h2 : ∑ k ∈ S.vertexFinset, b.1 k = 1 := b.2.2.2.2
    rw [sum_eq_zero fun k _ => h1 k] at h2
    exact zero_ne_one h2
  have huf : u ∈ (faceLink P r hrc).faces :=
    mem_faces_faceLink.2 ⟨hune, hud, hur ▸ y.2.2.2.1⟩
  have hω := fun a (ha : a ∈ u) => (place_of_mem H hr hrc huf ha).2
  have hypos : ∀ a ∈ u, 0 < y.1 a := fun a ha => (y.2.1 a).lt_of_ne'
    ((ne_zero_iff_mem_support y a).2 (hur ▸ mem_union_left _ ha))
  let z : ℕ → ℝ := fun a => if a ∈ u then y.1 a * sphereWeight S (g a) / t else 0
  have hz : ∀ a ∈ u, z a = y.1 a * sphereWeight S (g a) / t := fun a ha => if_pos ha
  have hzpos : ∀ a ∈ u, 0 < z a := fun a ha => by
    rw [hz a ha]
    exact div_pos (mul_pos (hypos a ha) (hω a ha)) ht0
  have hzout : ∀ a ∉ u, z a = 0 := fun a ha => if_neg ha
  have hzmem : z ∈ (faceLink P r hrc).points := by
    refine mem_points_of_mem_faces huf (fun a => ?_) hzout ?_
    · by_cases ha : a ∈ u
      exacts [(hzpos a ha).le, (hzout a ha).ge]
    · rw [sum_congr rfl hz, ← Finset.sum_div, div_eq_one_iff_eq ht0.ne']
      simp only [sphereWeight, mul_sum]
      rw [sum_comm, sum_congr rfl fun k _ => hodd k, ← mul_sum,
        show ∑ k ∈ S.vertexFinset, b.1 k = 1 from b.2.2.2.2, mul_one]
  have hzs : (faceLink P r hrc).support z = u := by
    ext a
    rw [← ne_zero_iff_mem_support ⟨z, hzmem⟩]
    exact ⟨fun h => by_contra fun ha => h (hzout a ha), fun ha => (hzpos a ha).ne'⟩
  refine ⟨⟨z, hzmem⟩, funext fun k => ?_⟩
  rw [evalAt_spherePlace, hzs]
  refine mul_left_cancel₀ ht0.ne' (Eq.trans ?_ (hodd k))
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  change t * (z a / _ * _) = _
  rw [hz a ha]
  have := (hω a ha).ne'
  field_simp

/-- The link of a top simplex of the plain sphere is the other sphere. -/
theorem equivalent_faceLink : Equivalent (faceLink P r hrc) S := by
  have hrf : r ∈ P.faces := mem_faces.2 (by rw [hr]; rfl)
  obtain ⟨p, hp⟩ := exists_support_eq hrf
  have hS1 : ∀ b : S.Space, ∑ k ∈ S.vertexFinset, b.1 k = 1 := fun b => b.2.2.2.2
  have hval : ∀ z : (faceLink P r hrc).Space, ∃ b : S.Space,
      evalAt (faceLink P r hrc) (spherePlace S g) z = b.1 ∧
        S.labelAt b = (faceLink P r hrc).labelAt z := fun z => by
    obtain ⟨t, ⟨y, hys, -, -, hyo⟩, ht⟩ :=
      ((eventually_lift H hr hrc hp z).and self_mem_nhdsWithin).exists
    have ht : 0 < t := ht
    have hz1 := sum_evalAt_spherePlace H hr hrc z
    have hO : oddPart ((joinSphere c x o S).support (h y).1) ≠ ∅ := fun h0 => by
      refine zero_ne_one ((sum_eq_zero fun k _ => ?_).symm.trans hz1)
      refine (mul_eq_zero.1 ((hyo k).symm.trans ?_)).resolve_left ht.ne'
      refine eq_zero_of_support_subset (h y) subset_rfl fun hk => ?_
      have := mem_oddPart.2 hk
      simp [h0] at this
    obtain ⟨β, b, hβ, hb, hbs⟩ := exists_odd_point (h y) hO
    obtain rfl : t = β := by
      rw [← mul_one t, ← hz1, mul_sum, sum_congr rfl fun k _ => (hyo k).symm.trans (hb k),
        ← mul_sum, hS1, mul_one]
    refine ⟨b, funext fun k => mul_left_cancel₀ ht.ne' ((hyo k).symm.trans (hb k)), ?_⟩
    have e := H.labelAt_eq y
    rwa [labelAt, label_joinSphere (h y).2.2.2.1, if_neg hO, ← hbs, labelAt, hys,
      ← label_faceLink z.2.2.2.1] at e
  have hinj : Function.Injective (evalAt (faceLink P r hrc) (spherePlace S g)) := fun z z' e => by
    obtain ⟨t, ⟨⟨y, -, hyu, hye, hyo⟩, y', -, hyu', hye', hyo'⟩, ht⟩ :=
      (((eventually_lift H hr hrc hp z).and (eventually_lift H hr hrc hp z')).and
        self_mem_nhdsWithin).exists
    have ht : 0 < t := ht
    obtain rfl : y = y' := h.injective (Subtype.ext (funext fun l => by
      rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
      · rw [hye, hye']
      · rw [hyo, hyo', e]))
    have key : ∀ (w : (faceLink P r hrc).Space) (a : ℕ), w.1 a ≠ 0 →
        a ∉ r ∧ sphereWeight S (g a) ≠ 0 := fun w a ha => by
      have ha := (ne_zero_iff_mem_support w a).1 ha
      exact ⟨disjoint_left.1 (mem_faces_faceLink.1 w.2.2.2.1).2.1 ha,
        (place_of_mem H hr hrc w.2.2.2.1 ha).2.ne'⟩
    refine Subtype.ext (funext fun a => ?_)
    by_contra hne
    obtain ⟨har, hω⟩ : a ∉ r ∧ sphereWeight S (g a) ≠ 0 := by
      by_cases h0 : z.1 a = 0
      · exact key z' a fun h1 => hne (h0.trans h1.symm)
      · exact key z a h0
    exact hne ((div_left_inj' hω).1 (mul_left_cancel₀ ht.ne' ((hyu a har).symm.trans (hyu' a har))))
  let g₂ : ℕ → ℕ → ℝ := fun v => Pi.single v 1
  have heval' : ∀ b : S.Space, evalAt S g₂ b = b.1 := fun b => by
    funext l
    simp only [evalAt, g₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, sum_ite_eq]
    split_ifs with hl
    · rfl
    · exact (b.2.2.1 l hl).symm
  refine ⟨isoOfEmbeddings _ S (spherePlace S g) g₂ hinj (fun b b' e =>
    Subtype.ext ((heval' b).symm.trans (e.trans (heval' b')))) (Set.Subset.antisymm
      (Set.range_subset_iff.2 fun z => ?_) (Set.range_subset_iff.2 fun b => ?_))
      (fun z b e => ?_) ?_⟩
  · obtain ⟨b, hb, -⟩ := hval z
    exact ⟨b, (heval' b).trans hb.symm⟩
  · obtain ⟨z, hz⟩ := exists_evalAt_eq H hr hrc b
    exact ⟨z, hz.trans (heval' b).symm⟩
  · obtain ⟨b', hb, hl⟩ := hval z
    rw [heval', hb] at e
    obtain rfl := Subtype.ext e
    exact hl
  intro s t k hs ht M hsT htT hM hM1 hrow
  obtain ⟨hsupp, hdet⟩ := of_single_eq_sum ht hM hrow
  obtain ⟨hfO, hfc, hfx⟩ := imageSimplex_plain H hr hrc
  set f := imageSimplex (joinSphere c x o S) g r with hf
  have hfm : ∀ l ∈ f, l % 2 = 0 := fun l hl => even_of_mem_imageSimplex H hr hrc hl
  obtain ⟨hf0, hfE, hc, -⟩ := label_joinSphere_eq hfx
  obtain ⟨hsr, hsrT⟩ := isTop_faceLink hsT
  obtain ⟨y, hty, htc⟩ := id htT
  have hfi : f = (evenPart f).image (2 * ·) := by
    conv_lhs => rw [eq_union_parts f, hfO, image_empty, Finset.union_empty]
  set T := t.image (2 * · + 1) ∪ f with hT
  have hTe : evenPart T = evenPart f := by
    ext v; simp [hT, mem_evenPart]
    omega
  have hTo : oddPart T = t := by
    ext v
    have : 2 * v + 1 ∉ f := fun h => by have := hfm _ h; omega
    simp [hT, mem_oddPart, this]
  have ht0 : t ≠ ∅ := (nonempty_of_mem_faces htT.mem_faces).ne_empty
  have hcO : (t.image (2 * · + 1)).card = k :=
    (card_image_of_injective _ strictMono_odd.injective).trans ht
  have hfT : Disjoint (t.image (2 * · + 1)) f := disjoint_left.2 fun l hl hl' => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 hl
    have := hfm _ hl'
    omega
  have hTT : (joinSphere c x o S).IsTop T := ⟨y, label_joinSphere_of
    ((nonempty_iff_ne_empty.2 hf0).mono subset_union_right).ne_empty (hTe ▸ hfE) hc
      (.inr ⟨hTo ▸ ht0, hTo ▸ hty⟩), by
    rw [card_union_of_disjoint hfT]; omega⟩
  have hgr : ∀ v ∈ r, ∀ l ∉ f, g v l = 0 := fun v hv l hl => H.apply_eq_zero hrf hv hl
  have hω : ∀ j, 0 < sphereWeight S (g (s.orderEmbOfFin hs j)) := fun j =>
    (place_of_mem H hr hrc hsT.mem_faces (orderEmbOfFin_mem s hs j)).2
  have hgs : ∀ v ∈ s, ∀ l ∉ T, g v l = 0 := fun v hv l hl => by
    obtain ⟨j, rfl⟩ : ∃ j, s.orderEmbOfFin hs j = v :=
      Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hv)
    rcases Nat.even_or_odd' l with ⟨a, rfl | rfl⟩
    · exact (place_of_mem H hr hrc hsT.mem_faces hv).1 _ (by omega) fun h =>
        hl (mem_union_right _ h)
    · exact (mul_eq_zero.1 (hsupp j a fun h => hl (mem_union_left _ (mem_image_of_mem
        (2 * · + 1) h)))).resolve_left (inv_ne_zero (hω j).ne')
  have hcS : (s ∪ r).card = k + r.card := by rw [card_union_of_disjoint hsr, hs]
  have hcT : T.card = k + r.card := by rw [card_union_of_disjoint hfT, hcO, hfc]
  have hD := frameDet_union hcS hcT rfl rfl hsr hfT hs rfl hcO hfc g fun v hv l hl =>
    hgr v hv l (disjoint_left.1 hfT hl)
  rw [frameDet_image strictMono_odd ht] at hD
  have hDt : frameDet t ht (fun j => spherePlace S g (s.orderEmbOfFin hs j)) =
      (∏ j, (sphereWeight S (g (s.orderEmbOfFin hs j)))⁻¹) *
        frameDet t ht fun j l => g (s.orderEmbOfFin hs j) (2 * l + 1) := Matrix.det_mul_column _ _
  have hW : 0 < ∏ j, (sphereWeight S (g (s.orderEmbOfFin hs j)))⁻¹ :=
    prod_pos fun j _ => inv_pos.2 (hω j)
  rw [hDt] at hdet
  set W := ∏ j, (sphereWeight S (g (s.orderEmbOfFin hs j)))⁻¹
  set D := frameDet t ht fun j l => g (s.orderEmbOfFin hs j) (2 * l + 1)
  have hE := frameDet_ne_zero hfc (fun j l hl => hgr _ (orderEmbOfFin_mem r rfl j) l hl)
    (H.linearIndependent hrf rfl)
  have h1 := H.orient_pos r f r.card rfl hfc ⟨x, hr, by omega⟩ ⟨x, hfx, by omega⟩
    (fun j l hl => hgr _ (orderEmbOfFin_mem r rfl j) l hl) hE
  set E := frameDet f hfc fun j => g (r.orderEmbOfFin rfl j)
  have hD0 : D ≠ 0 := fun h0 => by rw [h0, mul_zero, mul_zero] at hdet; exact zero_ne_one hdet
  have hu : ∀ u : ℤˣ, ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := fun u => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hu0 : ∀ u : ℤˣ, ((u : ℤ) : ℝ) ≠ 0 := fun u h0 => by
    have := hu u
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have h2 := H.orient_pos (s ∪ r) T _ hcS hcT hsrT hTT (fun j l hl => by
    rcases mem_union.1 (orderEmbOfFin_mem (s ∪ r) hcS j) with hv | hv
    exacts [hgs _ hv l hl, hgr _ hv l fun h => hl (mem_union_right _ h)])
    (hD ▸ mul_ne_zero (mul_ne_zero (hu0 _) (hu0 _)) (mul_ne_zero hD0 hE))
  rw [orient_joinSphere ⟨x, hfx, by omega⟩, if_pos hfO, hfO, image_empty, ← hfi,
    show shuffleSign ∅ f = 1 by simp [shuffleSign]] at h1
  rw [orient_joinSphere hTT, hTo, if_neg ht0, hTe, ← hfi, hD] at h2
  rw [orient_faceLink hsT]
  generalize (-1 : ℤˣ) ^ ((range (x.1 + 1 - c + 1) \ evenPart f).sum id) = τ at h1 h2
  generalize shuffleSign s r = σ at h2 ⊢
  generalize shuffleSign (t.image (2 * · + 1)) f = σ' at h2
  have h3 : 0 < M.det * D := (mul_pos_iff_of_pos_right hW).1 (lt_of_lt_of_eq one_pos
    (hdet.symm.trans (by ring)))
  refine (mul_pos_iff_of_pos_right (mul_pos h1 h2)).1
    (lt_of_lt_of_eq (mul_pos h3 (mul_self_pos.2 hE)) ?_)
  have e := congrArg₂ (· * ·) (hu (P.orient r)) (congrArg₂ (· * ·) (hu (P.orient (s ∪ r)))
    (congrArg₂ (· * ·) (hu (S.orient t)) (congrArg₂ (· * ·) (hu o) (congrArg₂ (· * ·) (hu τ)
      (congrArg₂ (· * ·) (hu σ) (hu σ'))))))
  simp only [mul_one] at e
  rw [← one_mul (M.det * D * (E * E)), ← e]
  push_cast
  ring

end Join

/-- The join of a plain sphere with a decorated sphere determines the class of the latter. -/
theorem equivalent_of_joinSphere {S T : StratifiedComplex L (x.1 + 1)} {o' : ℤˣ}
    (hc : c ≤ (x.1 : ℕ) + 1) (ho : c = (x.1 : ℕ) + 1 → o = o')
    (e : Equivalent (joinSphere c x o S) (joinSphere c x o' T)) : Equivalent S T := by
  obtain ⟨e⟩ := e
  rcases hc.eq_or_lt with rfl | hlt
  · -- the plain sphere is empty
    obtain rfl := ho rfl
    rw [joinSphere_self, joinSphere_self] at e
    obtain ⟨a, -⟩ := exists_iso_map (if o = 1 then S.reverse else S) strictMono_odd.injective.injOn
    obtain ⟨b, -⟩ := exists_iso_map (if o = 1 then T.reverse else T) strictMono_odd.injective.injOn
    have e' := (a.trans e).trans b.symm
    by_cases ho : o = 1
    · rw [if_pos ho, if_pos ho] at e'
      rw [← reverse_reverse_eq S, ← reverse_reverse_eq T]
      exact ⟨e'.reverse⟩
    · rw [if_neg ho, if_neg ho] at e'
      exact ⟨e'⟩
  · obtain ⟨R, g, g', C, H, H'⟩ := e.exists_linearCharts
    have hev : evenPart ((range (x.1 + 1 - c)).image (2 * ·)) = range (x.1 + 1 - c) := by
      ext v; simp [mem_evenPart]
    obtain ⟨r, hr, hrc, -⟩ := H.exists_imageSimplex_eq (x := x)
      (f := (range (x.1 + 1 - c)).image (2 * ·)) (label_joinSphere_of
        (image_eq_empty.not.2 (by rw [range_eq_empty_iff]; omega))
        (by rw [hev, range_add_one]; exact ssubset_insert notMem_range_self) hc
        (.inl ⟨by ext v; simp [mem_oddPart]; omega, rfl⟩))
    rw [card_image_of_injective _ (mul_right_injective₀ two_ne_zero), card_range] at hrc
    have hrc : r.card + c = x.1 + 1 := by omega
    exact equivalence_equivalent.trans (equivalence_equivalent.symm (equivalent_faceLink H hr hrc))
      (equivalent_faceLink H' hr hrc)

end DefectTQFT.DefectDataSanity

end

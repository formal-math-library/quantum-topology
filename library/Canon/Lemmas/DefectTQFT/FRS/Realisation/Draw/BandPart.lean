/-
Fans and edges in a band, joined by graphs over the radius.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Content
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Rays

/-!
# Fans and edges in bands

A part of the plane all of whose colours are the Frobenius object and each of whose coupons has
all its legs on one side is fixed by unordered lists of these legs: a coupon with the legs on its
top is a vertex, one with two legs on its bottom an edge.  The ribbons used in bands are graphs
over the radius, and the coupons rectangles facing either way.

## Main definitions

* `DefectTQFT.FRS.graphCurve χ p q`: the graph of `χ` run through from the radius `p` to `q`.
* `DefectTQFT.FRS.FansAndEdges`, `DefectTQFT.FRS.FansAndEdges.toPlanePart`: parts of vertices
  and edges.

## Main results

* `DefectTQFT.FRS.exists_rectangle_inner`, `DefectTQFT.FRS.exists_rectangle_side`.
* `DefectTQFT.FRS.FansAndEdges.ofGraphs`: rectangles joined by graphs over the radius.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

/-! ### Graphs over the radius -/

/-- The radius at the time `s` on the way from `p` to `q`. -/
def radiusAt (p q s : ℝ) : ℝ :=
  p + s * (q - p)

/-- The graph of `χ`, run through from the radius `p` to the radius `q`. -/
def graphCurve (χ : ℝ → ℝ) (p q s : ℝ) : Plane :=
  !₂[χ (radiusAt p q s), radiusAt p q s]

variable {χ : ℝ → ℝ} {p q s : ℝ}

@[simp] theorem radiusAt_zero : radiusAt p q 0 = p := by simp [radiusAt]

@[simp] theorem radiusAt_one : radiusAt p q 1 = q := by simp [radiusAt]

@[simp] theorem graphCurve_apply_zero : graphCurve χ p q s 0 = χ (radiusAt p q s) := by
  simp [graphCurve]

@[simp] theorem graphCurve_apply_one : graphCurve χ p q s 1 = radiusAt p q s := by
  simp [graphCurve]

theorem radiusAt_mem_uIcc (hs : s ∈ Icc (0 : ℝ) 1) : radiusAt p q s ∈ uIcc p q := by
  simpa [radiusAt] using (convex_uIcc p q).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hs

theorem radiusAt_injective (h : p ≠ q) : Function.Injective (radiusAt p q) := fun _ _ e =>
  mul_right_cancel₀ (sub_ne_zero.2 h.symm) (add_left_cancel e)

theorem hasDerivAt_radiusAt : HasDerivAt (radiusAt p q) (q - p) s :=
  (((hasDerivAt_id s).mul_const (q - p)).const_add p).congr_deriv (one_mul _)

theorem contDiffOn_graphCurve (hχ : ContDiffOn ℝ ∞ χ (uIcc p q)) :
    ContDiffOn ℝ ∞ (graphCurve χ p q) (Icc 0 1) := by
  have hr : ContDiff ℝ ∞ (radiusAt p q) := by unfold radiusAt; fun_prop
  refine (contDiffOn_piLp 2).2 fun i => ?_
  fin_cases i
  · exact (hχ.comp hr.contDiffOn fun _ hs => radiusAt_mem_uIcc hs).congr fun s _ => by simp
  · exact hr.contDiffOn.congr fun s _ => by simp

theorem derivWithin_graphCurve {d : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hd : HasDerivWithinAt χ d (uIcc p q) (radiusAt p q s)) :
    derivWithin (graphCurve χ p q) (Icc 0 1) s = !₂[d * (q - p), q - p] := by
  refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Icc zero_lt_one s hs)
  have hr := (hasDerivAt_radiusAt (p := p) (q := q) (s := s)).hasDerivWithinAt (s := Icc 0 1)
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  fin_cases i
  · simp only [graphCurve]
    refine ((hd.comp s hr fun _ hu => radiusAt_mem_uIcc hu).hasFDerivWithinAt.congr_fderiv ?_)
    ext
    simp
  · simp only [graphCurve]
    refine (hr.hasFDerivWithinAt.congr_fderiv ?_)
    ext
    simp

/-- The second component of the velocity of a graph is the speed of the radius. -/
theorem derivWithin_graphCurve_one (hχ : ContDiffOn ℝ ∞ χ (uIcc p q))
    (hs : s ∈ Icc (0 : ℝ) 1) : derivWithin (graphCurve χ p q) (Icc 0 1) s 1 = q - p := by
  rw [derivWithin_graphCurve hs
    ((hχ.differentiableOn (by simp) _ (radiusAt_mem_uIcc hs)).hasDerivWithinAt)]
  simp

theorem derivWithin_graphCurve_ne_zero (hχ : ContDiffOn ℝ ∞ χ (uIcc p q)) (h : p ≠ q)
    (hs : s ∈ Icc (0 : ℝ) 1) : derivWithin (graphCurve χ p q) (Icc 0 1) s ≠ 0 := fun e =>
  sub_ne_zero.2 h.symm <| by rw [← derivWithin_graphCurve_one hχ hs, e]; simp

/-! ### Rectangles facing inwards and sideways -/

/-- A rectangle facing the smaller radii: the mirror image of one facing the larger ones. -/
theorem exists_rectangle_inner {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (top : Bool) {lo hi a b : ℝ}
    (hlh : lo < hi) (hab : a < b) :
    ∃ o u v : Plane, 0 < σ * area u v ∧
      (∀ q ∈ unitSquare, affineSquare o u v q 0 ∈ Icc lo hi ∧
        affineSquare o u v q 1 ∈ Icc a b) ∧
      (∀ p ∈ Ioo lo hi, ∃ x ∈ Ioo (0 : ℝ) 1, affineSquare o u v (x, level top) = !₂[p, a]) ∧
      ∀ w : Plane, w 1 < 0 → LeavesSide u v top w := by
  obtain ⟨o, u, v, hpos, hbox, hpl, hl⟩ := exists_rectangle (σ := -σ)
    (by rcases hσ with h | h <;> simp [h]) top hlh (neg_lt_neg hab)
  set M : Plane → Plane := fun z => !₂[z 0, -z 1] with hM
  have hsq : ∀ q, affineSquare (M o) (M u) (M v) q = M (affineSquare o u v q) := fun q => by
    ext i
    fin_cases i <;> simp [hM, affineSquare]
    ring
  refine ⟨M o, M u, M v, ?_, fun q hq => ?_, fun p hp => ?_, fun w hw => ?_⟩
  · simp only [area, hM] at hpos ⊢
    simp at hpos ⊢
    linarith
  · obtain ⟨h0, h1⟩ := hbox q hq
    rw [hsq]
    exact ⟨by simpa [hM] using h0, by simp [hM]; constructor <;> linarith [h1.1, h1.2]⟩
  · obtain ⟨x, hx, e⟩ := hpl p hp
    exact ⟨x, hx, by rw [hsq, e]; ext i; fin_cases i <;> simp [hM]⟩
  · obtain ⟨c, β, hβ, e⟩ := hl (M w) (by simp [hM]; linarith)
    refine ⟨c, β, hβ, ?_⟩
    have e0 := congrArg (fun z : Plane => z 0) e
    have e1 := congrArg (fun z : Plane => z 1) e
    simp [hM] at e0 e1
    ext i
    fin_cases i <;> simp [hM] <;> linarith

/-- A rectangle facing the larger angles: one facing the larger radii, with the coordinates
exchanged. -/
theorem exists_rectangle_side {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (top : Bool) {lo hi a b : ℝ}
    (hlh : lo < hi) (hba : b < a) :
    ∃ o u v : Plane, 0 < σ * area u v ∧
      (∀ q ∈ unitSquare, affineSquare o u v q 0 ∈ Icc b a ∧
        affineSquare o u v q 1 ∈ Icc lo hi) ∧
      (∀ p ∈ Ioo lo hi, ∃ x ∈ Ioo (0 : ℝ) 1, affineSquare o u v (x, level top) = !₂[a, p]) ∧
      ∀ w : Plane, 0 < w 0 → LeavesSide u v top w := by
  obtain ⟨o, u, v, hpos, hbox, hpl, hl⟩ := exists_rectangle (σ := -σ)
    (by rcases hσ with h | h <;> simp [h]) top hlh hba
  set M : Plane → Plane := fun z => !₂[z 1, z 0] with hM
  have hsq : ∀ q, affineSquare (M o) (M u) (M v) q = M (affineSquare o u v q) := fun q => by
    ext i
    fin_cases i <;> simp [hM, affineSquare]
  refine ⟨M o, M u, M v, ?_, fun q hq => ?_, fun p hp => ?_, fun w hw => ?_⟩
  · simp only [area, hM] at hpos ⊢
    simp at hpos ⊢
    linarith
  · obtain ⟨h0, h1⟩ := hbox q hq
    rw [hsq]
    exact ⟨by simpa [hM] using h1, by simpa [hM] using h0⟩
  · obtain ⟨x, hx, e⟩ := hpl p hp
    exact ⟨x, hx, by rw [hsq, e]; ext i; fin_cases i <;> simp [hM]⟩
  · obtain ⟨c, β, hβ, e⟩ := hl (M w) (by simpa [hM] using hw)
    refine ⟨c, β, hβ, ?_⟩
    have e0 := congrArg (fun z : Plane => z 0) e
    have e1 := congrArg (fun z : Plane => z 1) e
    simp [hM] at e0 e1
    ext i
    fin_cases i <;> simp [hM] <;> linarith

/-! ### Vertices and edges -/

/-- Things with places, different things at different places, can be listed by their places. -/
theorem exists_perm_sorted {α : Type*} (l : List α) (hl : l.Nodup) (Q : α → ℝ → Prop)
    (hex : ∀ a ∈ l, ∃ x ∈ Ioo (0 : ℝ) 1, Q a x)
    (hun : ∀ a ∈ l, ∀ b ∈ l, ∀ x, Q a x → Q b x → a = b) :
    ∃ l' : List α, l'.Perm l ∧ ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ Q l' xs := by
  classical
  choose! x hx hQ using hex
  set l' := l.mergeSort fun a b => decide (x a ≤ x b) with hl'
  have hp : l'.Perm l := List.mergeSort_perm _ _
  have hle : l'.Pairwise fun a b => x a ≤ x b :=
    (List.pairwise_mergeSort (le := fun a b => decide (x a ≤ x b))
      (fun a b c h h' => by simp only [decide_eq_true_eq] at *; exact h.trans h')
      (fun a b => by simpa using le_total (x a) (x b)) l).imp fun h => by simpa using h
  refine ⟨l', hp, l'.map x, List.sortedLT_iff_pairwise.2 (List.pairwise_map.2 ?_), ?_, ?_⟩
  · refine (hle.and (hp.nodup_iff.2 hl)).imp_of_mem fun {a b} ha hb h => ?_
    exact lt_of_le_of_ne h.1 fun e => h.2 (hun a (hp.mem_iff.1 ha) b (hp.mem_iff.1 hb) _
      (hQ a (hp.mem_iff.1 ha)) (e ▸ hQ b (hp.mem_iff.1 hb)))
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    exact hx a (hp.mem_iff.1 ha)
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun a ha => hQ a (hp.mem_iff.1 ha)

/-- Data of a part of vertices and edges in the plane: the coupons are affine squares, and the
list `legs c` has the legs of the coupon `c`, all on its side `top c`, in any order. -/
structure FansAndEdges (U : Set Plane) (σ : ℝ) {n : ℕ} (pt vec : Fin n → Plane) (ι κ : Type) where
  /-- The side with the legs. -/
  top : ι → Bool
  /-- The corners of the squares. -/
  corner : ι → Plane
  /-- Their sides along the bases. -/
  base : ι → Plane
  /-- Their sides from bottom to top. -/
  height : ι → Plane
  /-- The curves of the inner ribbons. -/
  core : κ → ℝ → Plane
  /-- The legs. -/
  legs : ι → List (κ ⊕ Fin n)
  positive : ∀ c, 0 < σ * area (base c) (height c)
  square_mem : ∀ c, MapsTo (affineSquare (corner c) (base c) (height c)) unitSquare U
  square_disjoint : ∀ c c', c ≠ c' →
    Disjoint (affineSquare (corner c) (base c) (height c) '' unitSquare)
      (affineSquare (corner c') (base c') (height c') '' unitSquare)
  core_smooth : ∀ r, ContDiffOn ℝ ∞ (core r) (Icc 0 1)
  core_mem : ∀ r, MapsTo (core r) (Icc 0 1) U
  core_regular : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, derivWithin (core r) (Icc 0 1) s ≠ 0
  core_injective : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    core r s = core r' s' → r = r' ∧ s = s'
  pt_injective : Function.Injective pt
  core_pt : ∀ r j, ∀ s ∈ Icc (0 : ℝ) 1, core r s ≠ pt j
  core_square : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1,
    core r s ∈ affineSquare (corner c) (base c) (height c) '' unitSquare →
      Sum.inl r ∈ legs c ∧ s = level (!top c)
  slot_leg : ∀ j, ∃ c, top c = true ∧ Sum.inr j ∈ legs c
  legs_out : ∀ c j, Sum.inr j ∈ legs c → top c = true
  legs_nodup : ∀ c, (legs c).Nodup
  legs_unique : ∀ c c' x, top c = top c' → x ∈ legs c → x ∈ legs c' → c = c'
  legs_nonempty : ∀ c, legs c ≠ []
  legs_two : ∀ c, top c = false → (legs c).length = 2
  attached : ∀ c, ∀ l ∈ legs c, ∃ x ∈ Ioo (0 : ℝ) 1, Sum.elim
    (fun r => core r (level (!top c)) =
        affineSquare (corner c) (base c) (height c) (x, level (top c)) ∧
      LeavesSide (base c) (height c) (top c)
        (-outward (!top c) • derivWithin (core r) (Icc 0 1) (level (!top c))))
    (fun j => pt j = affineSquare (corner c) (base c) (height c) (x, level (top c)) ∧
      LeavesSide (base c) (height c) (top c) (vec j)) l

namespace FansAndEdges

variable {U : Set Plane} {σ : ℝ} {n : ℕ} {pt vec : Fin n → Plane} {ι κ : Type}
  (F : FansAndEdges U σ pt vec ι κ)

/-- The legs of a coupon can be listed by their places. -/
theorem exists_sorted_legs (c : ι) :
    ∃ l : List (κ ⊕ Fin n), l.Perm (F.legs c) ∧ ∃ xs : List ℝ, xs.SortedLT ∧
      (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧ List.Forall₂ (fun l x => Sum.elim
      (fun r => F.core r (level (!F.top c)) =
          affineSquare (F.corner c) (F.base c) (F.height c) (x, level (F.top c)) ∧
        LeavesSide (F.base c) (F.height c) (F.top c)
          (-outward (!F.top c) • derivWithin (F.core r) (Icc 0 1) (level (!F.top c))))
      (fun j => pt j = affineSquare (F.corner c) (F.base c) (F.height c) (x, level (F.top c)) ∧
        LeavesSide (F.base c) (F.height c) (F.top c) (vec j)) l) l xs := by
  refine exists_perm_sorted _ (F.legs_nodup c) _ (F.attached c) ?_
  have hl : level (!F.top c) ∈ Icc (0 : ℝ) 1 := by cases F.top c <;> simp [level]
  rintro (r | j) - (r' | j') - x h h'
  · exact congrArg _ (F.core_injective r r' _ hl _ hl (h.1.trans h'.1.symm)).1
  · exact absurd (h.1.trans h'.1.symm) (F.core_pt r j' _ hl)
  · exact absurd (h'.1.trans h.1.symm) (F.core_pt r' j _ hl)
  · exact congrArg _ (F.pt_injective (h.1.trans h'.1.symm))

/-- The legs of a coupon in the order of their places. -/
def sortedLegs (c : ι) : List (κ ⊕ Fin n) :=
  (F.exists_sorted_legs c).choose

theorem sortedLegs_perm (c : ι) : (F.sortedLegs c).Perm (F.legs c) :=
  (F.exists_sorted_legs c).choose_spec.1

theorem map_sortedLegs {α : Type*} (f : κ ⊕ Fin n → α) {M : α} (h : ∀ l, f l = M) (c : ι) :
    (F.sortedLegs c).map f = List.replicate (F.legs c).length M := by
  rw [List.eq_replicate_iff]
  refine ⟨(List.length_map _).trans (F.sortedLegs_perm c).length_eq, fun b hb => ?_⟩
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hb
  exact h l

/-- The points of the part. -/
def image : Set Plane :=
  (⋃ c, affineSquare (F.corner c) (F.base c) (F.height c) '' unitSquare) ∪
    ⋃ r, F.core r '' Icc 0 1

/-- A leg ends on its coupon. -/
theorem core_mem_square {c : ι} {r : κ} (h : Sum.inl r ∈ F.legs c) :
    F.core r (level (!F.top c)) ∈
      affineSquare (F.corner c) (F.base c) (F.height c) '' unitSquare := by
  obtain ⟨x, hx, e, -⟩ := F.attached c _ h
  exact ⟨_, ⟨Ioo_subset_Icc_self hx, by cases F.top c <;> simp [level]⟩, e.symm⟩

theorem isPreconnected_square (c : ι) :
    IsPreconnected (affineSquare (F.corner c) (F.base c) (F.height c) '' unitSquare) :=
  (isPreconnected_Icc.prod isPreconnected_Icc).image _
    (contDiff_affineSquare _ _ _).continuous.continuousOn

theorem isPreconnected_core (r : κ) : IsPreconnected (F.core r '' Icc 0 1) :=
  isPreconnected_Icc.image _ (F.core_smooth r).continuousOn

/-- **Graphs and rectangles in a band.** Coupons in separated boxes, joined by graphs over the
radius which meet the boxes at most in their ends at legs. -/
def ofGraphs {r R σ : ℝ} {pt vec : Fin n → Plane} (top : ι → Bool) (o u v : ι → Plane)
    (legs : ι → List (κ ⊕ Fin n)) (lo hi bot high : ι → ℝ) (χ : κ → ℝ → ℝ) (p q : κ → ℝ)
    (hpos : ∀ c, 0 < σ * area (u c) (v c))
    (hbox : ∀ c, ∀ z ∈ unitSquare, affineSquare (o c) (u c) (v c) z 0 ∈ Icc (lo c) (hi c) ∧
      affineSquare (o c) (u c) (v c) z 1 ∈ Icc (bot c) (high c))
    (hband : ∀ c, 0 < lo c ∧ hi c < 2 * Real.pi ∧ r ≤ bot c ∧ high c ≤ R)
    (hsep : ∀ c c', c ≠ c' → hi c < lo c' ∨ hi c' < lo c ∨ high c < bot c' ∨ high c' < bot c)
    (hne : ∀ i, p i ≠ q i) (hsmooth : ∀ i, ContDiffOn ℝ ∞ (χ i) (uIcc (p i) (q i)))
    (hmem : ∀ i, ∀ ρ ∈ uIcc (p i) (q i), χ i ρ ∈ Ioo 0 (2 * Real.pi) ∧ ρ ∈ Icc r R)
    (hcross : ∀ i i', i ≠ i' → ∀ ρ ∈ uIcc (p i) (q i), ρ ∈ uIcc (p i') (q i') → χ i ρ ≠ χ i' ρ)
    (hpt : Function.Injective pt)
    (hcpt : ∀ i j, ∀ ρ ∈ uIcc (p i) (q i), (!₂[χ i ρ, ρ] : Plane) ≠ pt j)
    (hmeet : ∀ i c, ∀ ρ ∈ uIcc (p i) (q i), χ i ρ ∈ Icc (lo c) (hi c) →
      ρ ∈ Icc (bot c) (high c) →
        Sum.inl i ∈ legs c ∧ ρ = radiusAt (p i) (q i) (level (!top c)))
    (hslot : ∀ j, ∃ c, top c = true ∧ Sum.inr j ∈ legs c)
    (hout : ∀ c j, Sum.inr j ∈ legs c → top c = true) (hnodup : ∀ c, (legs c).Nodup)
    (huniq : ∀ c c' x, top c = top c' → x ∈ legs c → x ∈ legs c' → c = c')
    (hnil : ∀ c, legs c ≠ []) (htwo : ∀ c, top c = false → (legs c).length = 2)
    (hatt : ∀ c, ∀ l ∈ legs c, ∃ x ∈ Ioo (0 : ℝ) 1, Sum.elim
      (fun i => graphCurve (χ i) (p i) (q i) (level (!top c)) =
          affineSquare (o c) (u c) (v c) (x, level (top c)) ∧
        LeavesSide (u c) (v c) (top c)
          (-outward (!top c) •
            derivWithin (graphCurve (χ i) (p i) (q i)) (Icc 0 1) (level (!top c))))
      (fun j => pt j = affineSquare (o c) (u c) (v c) (x, level (top c)) ∧
        LeavesSide (u c) (v c) (top c) (vec j)) l) :
    FansAndEdges (band r R) σ pt vec ι κ where
  top := top
  corner := o
  base := u
  height := v
  core i := graphCurve (χ i) (p i) (q i)
  legs := legs
  positive := hpos
  square_mem c z hz := by
    obtain ⟨h0, h1⟩ := hbox c z hz
    obtain ⟨b0, b1, b2, b3⟩ := hband c
    exact ⟨⟨b0.trans_le h0.1, h0.2.trans_lt b1⟩, b2.trans h1.1, h1.2.trans b3⟩
  square_disjoint c c' hcc := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    obtain ⟨h0, h1⟩ := hbox c z hz
    obtain ⟨h0', h1'⟩ := hbox c' z' hz'
    rw [e] at h0' h1'
    rcases hsep c c' hcc with h | h | h | h <;> linarith [h0.1, h0.2, h0'.1, h0'.2, h1.1, h1.2,
      h1'.1, h1'.2]
  core_smooth i := contDiffOn_graphCurve (hsmooth i)
  core_mem i s hs := by
    obtain ⟨h0, h1⟩ := hmem i _ (radiusAt_mem_uIcc hs)
    exact ⟨by simpa using h0, by simpa using h1⟩
  core_regular i s hs := derivWithin_graphCurve_ne_zero (hsmooth i) (hne i) hs
  core_injective i i' s hs s' hs' e := by
    have e0 : χ i (radiusAt (p i) (q i) s) = χ i' (radiusAt (p i') (q i') s') := by
      simpa using congrArg (fun z : Plane => z 0) e
    have e1 : radiusAt (p i) (q i) s = radiusAt (p i') (q i') s' := by
      simpa using congrArg (fun z : Plane => z 1) e
    obtain rfl : i = i' := by
      by_contra hii
      refine hcross i i' hii _ (radiusAt_mem_uIcc hs) (e1 ▸ radiusAt_mem_uIcc hs') ?_
      rw [e0, e1]
    exact ⟨rfl, radiusAt_injective (hne i) e1⟩
  pt_injective := hpt
  core_pt i j s hs := hcpt i j _ (radiusAt_mem_uIcc hs)
  core_square i c s hs := by
    rintro ⟨z, hz, e⟩
    obtain ⟨h0, h1⟩ := hbox c z hz
    rw [e] at h0 h1
    obtain ⟨hl, he⟩ := hmeet i c _ (radiusAt_mem_uIcc hs) (by simpa using h0) (by simpa using h1)
    exact ⟨hl, radiusAt_injective (hne i) he⟩
  slot_leg := hslot
  legs_out := hout
  legs_nodup := hnodup
  legs_unique := huniq
  legs_nonempty := hnil
  legs_two := htwo
  attached := hatt

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] [Fintype ι] [Fintype κ]

variable (X : WorldSheet k A) in
/-- **The part of vertices and edges**, all coloured by the Frobenius object. -/
def toPlanePart : PlanePart X U σ n pt vec (fun _ => true) (fun _ => A) where
  Coupon := ι
  Inner := κ
  colour _ := A
  kind c := if F.top c then .vertex else .edge
  corner := F.corner
  base := F.base
  height := F.height
  core := F.core
  legs c t := if t = F.top c then F.sortedLegs c else []
  morph c := if F.top c then Arrow.mk (FrobeniusNetwork.fan A ((F.legs c).length - 1))
    else Arrow.mk (FrobeniusNetwork.pairing A)
  morph_left c := by
    by_cases ht : F.top c = true
    · rw [if_pos ht, if_neg (by simp [ht])]
      rfl
    · rw [if_neg ht, if_pos (by simpa using ht),
        F.map_sortedLegs _ (M := A) (by rintro (r | j) <;> rfl), F.legs_two c (by simpa using ht)]
      rfl
  morph_right c := by
    by_cases ht : F.top c = true
    · rw [if_pos ht, if_pos ht.symm, F.map_sortedLegs _ (M := A) (by rintro (r | j) <;> rfl),
        ← Nat.sub_add_cancel (List.length_pos_iff.2 (F.legs_nonempty c))]
      rfl
    · rw [if_neg ht, if_neg (fun e => ht e.symm)]
      rfl
  positive := F.positive
  square_mem := F.square_mem
  square_disjoint := F.square_disjoint
  core_smooth := F.core_smooth
  core_mem := F.core_mem
  core_regular := F.core_regular
  core_injective := F.core_injective
  core_square r c s hs q hq e := by
    obtain ⟨hr, hse⟩ := F.core_square r c s hs ⟨q, hq, e.symm⟩
    refine ⟨F.top c, by rw [if_pos rfl]; exact (F.sortedLegs_perm c).mem_iff.2 hr, hse, ?_⟩
    obtain ⟨x, -, hx, -⟩ := F.attached c _ hr
    have := affineSquare_injective (fun h0 => (F.positive c).ne' (by rw [h0, mul_zero]))
      (e.symm.trans (hse ▸ hx))
    rw [this]
  pt_mem j := by
    obtain ⟨c, hc, hj⟩ := F.slot_leg j
    obtain ⟨x, hx, e, -⟩ := F.attached c _ hj
    rw [e]
    exact F.square_mem c ⟨Ioo_subset_Icc_self hx, by cases F.top c <;> simp [level]⟩
  core_pt := F.core_pt
  legs_nodup c t := by
    split_ifs
    · exact (F.sortedLegs_perm c).nodup_iff.2 (F.legs_nodup c)
    · exact List.nodup_nil
  legs_unique c c' t x hx hx' := by
    by_cases h : t = F.top c
    swap
    · simp [h] at hx
    by_cases h' : t = F.top c'
    swap
    · simp [h'] at hx'
    rw [if_pos h] at hx
    rw [if_pos h'] at hx'
    exact F.legs_unique c c' x (h.symm.trans h') ((F.sortedLegs_perm c).mem_iff.1 hx)
      ((F.sortedLegs_perm c').mem_iff.1 hx')
  legs_out c t j hj := by
    split_ifs at hj with h
    · exact h.trans (F.legs_out c j ((F.sortedLegs_perm c).mem_iff.1 hj))
    · simp at hj
  slot_leg j := by
    obtain ⟨c, hc, hj⟩ := F.slot_leg j
    exact ⟨c, by rw [if_pos hc.symm]; exact (F.sortedLegs_perm c).mem_iff.2 hj⟩
  legs_attached c t := by
    by_cases h : t = F.top c
    · subst h
      rw [if_pos rfl]
      exact (F.exists_sorted_legs c).choose_spec.2
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp,
        by rw [if_neg h]; exact List.Forall₂.nil⟩

variable {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- The legs of the part. -/
theorem mem_legs_toPlanePart {c : ι} {t : Bool} {l : κ ⊕ Fin n} :
    l ∈ (F.toPlanePart X).legs c t ↔ t = F.top c ∧ l ∈ F.legs c := by
  show l ∈ (if t = F.top c then F.sortedLegs c else []) ↔ _
  split_ifs with h <;> simp [h, (F.sortedLegs_perm c).mem_iff]

omit [RightRigidCategory C] in
/-- The coupons of the part are vertices and edges. -/
theorem isFanOrEdge_toPlanePart {Φ : Plane → X.carrier} (hD : IsDrawingMap Φ U)
    (hσ : ∀ z ∈ U, ∀ a b : Plane, 0 < σ * area a b →
      IsPositivePair X.orientation (Φ z) (drawDeriv Φ U z a) (drawDeriv Φ U z b))
    (hint : ∀ c, ∀ q ∈ unitSquare,
      Φ ((F.toPlanePart X).square c q) ∈ (𝓡∂ 2).interior X.carrier) (c : ι) :
    ((F.toPlanePart X).toLocalPart hD hσ hint).IsFanOrEdge c := by
  cases ht : F.top c
  · refine Or.inr ?_
    obtain ⟨a, b, hab⟩ := List.length_eq_two.1
      ((F.sortedLegs_perm c).length_eq.trans (F.legs_two c ht))
    exact ⟨a, b, by simp [PlanePart.toLocalPart, toPlanePart, ht],
      by simp [PlanePart.toLocalPart, toPlanePart, ht, hab],
      by simp [PlanePart.toLocalPart, toPlanePart, ht],
      by simp [PlanePart.toLocalPart, toPlanePart, ht]⟩
  · refine Or.inl ⟨(F.legs c).length - 1, ?_, ?_, ?_, ?_⟩ <;>
      simp [PlanePart.toLocalPart, toPlanePart, ht, (F.sortedLegs_perm c).length_eq,
        Nat.sub_add_cancel (List.length_pos_iff.2 (F.legs_nonempty c))]

end FansAndEdges

end DefectTQFT.FRS

end

/-
The sides of a placed pattern sphere along the edges of its complex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PatternSphere

/-!
# Crossing a placed pattern along an edge

Near a point of a reduced pattern on an interior edge, in each tetrahedron at the edge, the surface
is the zero set of the largest of some linear forms that are negative towards one end of the edge
and positive towards the other.  So every nearby point off the surface is joined off the surface by
a segment to one of two points of the edge, before and after it.  If the complement of the surface
is two open sets with the surface in both closures, the edge changes sets at every point, and the
ends of an edge are in one set exactly when the number of points on it is even.

## Main results

* `LowDimensionalTopology.Tower.exists_flip`: the edge changes sides at a point of the pattern.
* `LowDimensionalTopology.Tower.mem_iff_mem_iff_even_count`: **parity across a pattern sphere**.
-/

open Set Metric Topology AffineMap
open Canon Canon.TetraComplex Canon.TetraComplex.Pattern Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A proposition on an interval that is constant off finitely many numbers and changes at each of
them is the same at both ends exactly when they are even in number. -/
theorem iff_iff_even_card {Q : ℝ → Prop} {a b : ℝ} (A : Finset ℝ) (hab : a ≤ b)
    (hA : ∀ m ∈ A, m ∈ Ioo a b)
    (hconst : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ m ∈ A, m ∉ Icc u v) → (Q u ↔ Q v))
    (hflip : ∀ m ∈ A, ∃ δ > 0, ∀ u ∈ Ioo (m - δ) m, ∀ v ∈ Ioo m (m + δ), ¬(Q u ↔ Q v)) :
    (Q a ↔ Q b) ↔ Even A.card := by
  induction A using Finset.induction_on_max generalizing b with
  | empty => simpa using hconst a b le_rfl hab le_rfl (by simp)
  | insert m A hmax ih =>
    have hm := hA m (Finset.mem_insert_self m A)
    have hmA : m ∉ A := fun h => (hmax m h).false
    obtain ⟨δ, hδ, hδm⟩ := hflip m (Finset.mem_insert_self m A)
    obtain ⟨l, ⟨hla, hlA⟩, hlm, hlδ⟩ :
        ∃ l, (a ≤ l ∧ ∀ k ∈ A, k ≤ l) ∧ l < m ∧ m - δ ≤ l := by
      refine ⟨(insert a (insert (m - δ) A)).max' (Finset.insert_nonempty _ _),
        ⟨Finset.le_max' _ _ (by simp), fun k hk => Finset.le_max' _ _ (by simp [hk])⟩, ?_,
        Finset.le_max' _ _ (by simp)⟩
      rw [Finset.max'_lt_iff]
      intro k hk
      simp only [Finset.mem_insert] at hk
      rcases hk with rfl | rfl | hk
      exacts [hm.1, by linarith, hmax k hk]
    set c := (l + m) / 2
    have hc : c ∈ Ioo l m := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
    set d := min b (m + δ / 2)
    have hd : d ∈ Ioc m b := ⟨lt_min hm.2 (by linarith), min_le_left _ _⟩
    have hAc : ∀ k ∈ A, k ∈ Ioo a c := fun k hk =>
      ⟨(hA k (Finset.mem_insert_of_mem hk)).1, (hlA k hk).trans_lt hc.1⟩
    have h1 : (Q a ↔ Q c) ↔ Even A.card :=
      ih (hla.trans hc.1.le) hAc (fun u v hu huv hv hfree =>
        hconst u v hu huv (hv.trans (hc.2.trans hm.2).le) fun k hk => by
          rcases Finset.mem_insert.1 hk with rfl | hk'
          · exact fun h => (hc.2.trans_le (h.2.trans hv)).false
          · exact hfree k hk')
        fun k hk => hflip k (Finset.mem_insert_of_mem hk)
    have h2 : ¬(Q c ↔ Q d) := hδm c ⟨hlδ.trans_lt hc.1, hc.2⟩ d
      ⟨hd.1, (min_le_right _ _).trans_lt (by linarith)⟩
    have h3 : Q d ↔ Q b := hconst d b ((hla.trans hc.1.le).trans (hc.2.trans hd.1).le) hd.2 le_rfl
      fun k hk => by
        rcases Finset.mem_insert.1 hk with rfl | hk'
        · exact fun h => (hd.1.trans_le h.1).false
        · exact fun h => ((hmax k hk').trans (hd.1.trans_le h.1)).false
    rw [Finset.card_insert_of_notMem hmA, Nat.even_add_one, ← h1]
    tauto

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {x : V → EuclideanSpace ℝ (Fin 3)} {p q : V} {y : Finset V × ℤ}

/-- A point of a pattern is a corner of a triangle of the surface in each tetrahedron at it. -/
theorem exists_cell_of_pts (hR : P.IsReduced) {s : Finset V} (hs : s ∈ K.tets) (hy : y ∈ P.pts)
    (hys : y.1 ⊆ s) : ∃ C ∈ P.curvesIn s, y ∈ C ∧ ∃ t ∈ cells s C, y ∈ t := by
  have hyC : y ∈ P.ptsIn s := Finset.mem_filter.2 ⟨hy, hys⟩
  have hC : P.curve hs ⟨y, hyC⟩ ∈ P.curvesIn s := (mem_curvesIn hs).2 ⟨_, rfl⟩
  exact ⟨_, hC, self_mem_curve hs ⟨y, hyC⟩,
    (hR.isTriangulation_cells hs hC).basic.2.1 y (self_mem_curve hs ⟨y, hyC⟩)⟩

/-- The place of a point on an edge as a point of the segment between the ends. -/
theorem realize_place_eq (he : {p, q} ∈ K.edges) (hpq : p ≠ q) (hy : y ∈ P.pts)
    (hye : y.1 = {p, q}) :
    K.realize x (place y) = lineMap (x p) (x q) (place y q) ∧ place y q ∈ Ioo (0 : ℝ) 1 := by
  have hw : PLDisc.IsWeight ({p, q} : Finset V) (place y) := hye ▸ isWeight_place (P.card_fst hy)
  obtain ⟨s, hs, hes, -⟩ := K.mem_edges.1 he
  have hsum := hw.sum_eq
  rw [Finset.sum_pair hpq] at hsum
  refine ⟨?_, place_pos (by simp [hye]), ?_⟩
  · rw [show K.realize x (place y) = ∑ u ∈ ({p, q} : Finset V), place y u • x u from
      (hw.mono (x := x) fun u hu => Finset.mem_biUnion.2 ⟨s, hs, hes hu⟩).2,
      Finset.sum_pair hpq, lineMap_apply_module, show place y p = 1 - place y q by linarith]
  · linarith [place_pos (y := y) (v := p) (by simp [hye])]

/-- A point inside an edge is only in the tetrahedra at the edge. -/
theorem subset_of_lineMap_mem (hx : K.IsEmbeddedAt x) (he : {p, q} ∈ K.edges) (hpq : p ≠ q)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {s : Finset V} (hs : s ∈ K.tets)
    (hz : lineMap (x p) (x q) τ ∈ convexHull ℝ (x '' (s : Set V))) : {p, q} ⊆ s := by
  classical
  obtain ⟨r, hr, her, -⟩ := K.mem_edges.1 he
  obtain ⟨w, hw, hwz⟩ := PLDisc.exists_weight_of_mem_convexHull hz
  let v : V → ℝ := fun u => if u = p then 1 - τ else if u = q then τ else 0
  have hv : PLDisc.IsWeight ({p, q} : Finset V) v := ⟨fun u => by
      simp only [v]; split_ifs <;> linarith [hτ.1, hτ.2], fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [v, hu.1, hu.2], by rw [Finset.sum_pair hpq]; simp [v, hpq.symm]⟩
  obtain ⟨hvr, hvsum⟩ := hv.mono (x := x) her
  have he' := hx s hs r hr w v hw hvr (by
    rw [hwz, hvsum, Finset.sum_pair hpq, lineMap_apply_module]
    simp [v, hpq.symm])
  intro u hu
  by_contra hus
  have h0 : v u = 0 := (congrFun he' u).symm.trans (hw.eq_zero u hus)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · simp only [v, if_pos] at h0
    linarith [hτ.2]
  · simp only [v, if_neg hpq.symm, if_pos] at h0
    linarith [hτ.1]

/-- In a tetrahedron at a point of the pattern on an edge, near the point the surface is the zero
set of the largest of finitely many affine functions that vanish there and change sign along the
edge, in one direction for all. -/
theorem exists_local_forms (hx : K.IsEmbeddedAt x) (hR : P.IsReduced) {s : Finset V}
    (hs : s ∈ K.tets) (hpq : p ≠ q) (hes : {p, q} ⊆ s) (hy : y ∈ P.pts) (hye : y.1 = {p, q}) :
    ∃ a b, (a = p ∧ b = q ∨ a = q ∧ b = p) ∧
      ∃ F : Finset (EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ),
        (∀ f ∈ F, f (K.realize x (place y)) = 0 ∧ f (x a) < 0 ∧ 0 < f (x b)) ∧
        ∀ᶠ z in 𝓝 (K.realize x (place y)), z ∈ convexHull ℝ (x '' (s : Set V)) →
          (z ∈ patternSpace x P ↔ (∀ f ∈ F, f z ≤ 0) ∧ ∃ f ∈ F, f z = 0) := by
  classical
  obtain ⟨C, hC, hyC, t₀, ht₀, hyt₀⟩ := exists_cell_of_pts hR hs hy (hye.trans_subset hes)
  obtain ⟨G, hG, hsign, hcurve⟩ := hR.exists_fold hs hC
  have hp : p ∈ s := hes (by simp)
  have hq : q ∈ s := hes (by simp)
  set U := curvePart s C
  obtain ⟨a, b, hab, haU, hbU⟩ :
      ∃ a b, (a = p ∧ b = q ∨ a = q ∧ b = p) ∧ a ∈ U ∧ b ∉ U := by
    have h := ((hR.curve_edges hs hC).2.2.2 hp hq hpq).1 ⟨y, hyC, hye⟩
    by_cases hpU : p ∈ U
    · exact ⟨p, q, Or.inl ⟨rfl, rfl⟩, hpU, fun hqU => h (iff_of_true hpU hqU)⟩
    · exact ⟨q, p, Or.inr ⟨rfl, rfl⟩, not_not.1 fun hqU => h (iff_of_false hpU hqU), hpU⟩
  have has : a ∈ s := by rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hbs : b ∈ s := by rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  let Φ : (V → ℝ) → EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ :=
    fun γ => ∑ v ∈ s, γ v • hx.coord hs v
  have hΦ : ∀ γ z, Φ γ z = ∑ v ∈ s, γ v * hx.coord hs v z := fun γ z => by
    have h : ∀ r : Finset V, (∑ v ∈ r, γ v • hx.coord hs v) z =
        ∑ v ∈ r, γ v * hx.coord hs v z := fun r => by
      induction r using Finset.induction_on with
      | empty => simp
      | insert v r hv ih => simp [Finset.sum_insert hv, ← ih]
    exact h s
  set z₀ := K.realize x (place y)
  have hwy : PLDisc.IsWeight s (place y) :=
    ((isWeight_place (P.card_fst hy)).mono (x := x) (hye.trans_subset hes)).1
  have hz₀ : z₀ = ∑ v ∈ s, place y v • x v :=
    (hwy.mono (x := x) fun u hu => Finset.mem_biUnion.2 ⟨s, hs, hu⟩).2
  have hco : ∀ v ∈ s, hx.coord hs v z₀ = place y v := fun v hv => by
    rw [hz₀]; exact hx.coord_eq hs hwy.sum_eq hv
  have hat : ∀ γ, Φ γ z₀ = ∑ v ∈ s, γ v * place y v := fun γ => by
    rw [hΦ]; exact Finset.sum_congr rfl fun v hv => by rw [hco v hv]
  have hvert : ∀ γ, ∀ c ∈ s, Φ γ (x c) = γ c := fun γ c hc => by
    rw [hΦ, Finset.sum_eq_single_of_mem c hc fun v hv hne => by
      rw [hx.coord_vertex hs hc hv, if_neg hne, mul_zero], hx.coord_vertex hs hc hc]
    simp
  have hzero : place y ∈ curveDisc s C := by
    simp only [curveDisc, mem_iUnion]
    exact ⟨t₀, ht₀, subset_convexHull ℝ _ ⟨y, hyt₀, rfl⟩⟩
  rw [hcurve] at hzero
  refine ⟨a, b, hab, (G.filter fun γ => Φ γ z₀ = 0).image Φ, fun f hf => ?_, ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨hγ, h0⟩ := Finset.mem_filter.1 hγ
    exact ⟨h0, (hvert γ a has).trans_lt ((hsign γ hγ).1 a haU),
      ((hsign γ hγ).2 b hbs hbU).trans_eq (hvert γ b hbs).symm⟩
  -- the forms that are negative at the point stay negative, and the other curves stay away
  have hneg : ∀ᶠ z in 𝓝 z₀, ∀ γ ∈ G, Φ γ z₀ ≠ 0 → Φ γ z < 0 := by
    refine (Finset.eventually_all G).2 fun γ hγ => ?_
    by_cases h0 : Φ γ z₀ = 0
    · exact Filter.Eventually.of_forall fun z h => absurd h0 h
    · have : Φ γ z₀ < 0 := lt_of_le_of_ne ((hat γ).trans_le ((Finset.le_sup'
        (fun γ => ∑ v ∈ s, γ v * place y v) hγ).trans hzero.2.le)) h0
      exact ((Φ γ).continuous.continuousAt.eventually_lt continuousAt_const this).mono
        fun z hz _ => hz
  let crd : EuclideanSpace ℝ (Fin 3) → V → ℝ :=
    fun z v => if v ∈ s then hx.coord hs v z else 0
  have hcrd : ∀ z ∈ convexHull ℝ (x '' (s : Set V)),
      PLDisc.IsWeight s (crd z) ∧ ∑ v ∈ s, crd z v • x v = z := fun z hz => by
    refine ⟨⟨fun v => ?_, fun v hv => if_neg hv, ?_⟩, ?_⟩
    · simp only [crd]
      split_ifs with hv
      exacts [(hx.mem_tet_iff hs).1 hz v hv, le_rfl]
    · exact (Finset.sum_congr rfl fun v hv => if_pos hv).trans (hx.sum_coord hs z)
    · exact (Finset.sum_congr rfl fun v hv => by simp only [crd, if_pos hv]).trans
        (hx.sum_coord_smul hs z)
  have haway : ∀ᶠ z in 𝓝 z₀, ∀ C' ∈ P.curvesIn s, C' ≠ C → z ∉ K.realize x '' curveDisc s C' := by
    refine (Finset.eventually_all _).2 fun C' hC' => ?_
    by_cases hne : C' = C
    · exact Filter.Eventually.of_forall fun z h => absurd hne h
    have hclosed : IsClosed (K.realize x '' curveDisc s C') := by
      simp only [curveDisc, image_iUnion]
      refine isClosed_biUnion_finset fun t _ => ?_
      have himg : K.realize x '' convexHull ℝ (place '' (t : Set (Finset V × ℤ))) =
          convexHull ℝ ((fun u => K.realize x (place u)) '' (t : Set (Finset V × ℤ))) := by
        ext z
        constructor
        · rintro ⟨p', hp', rfl⟩
          obtain ⟨w, hw, rfl⟩ := PLDisc.exists_weight_of_mem_convexHull hp'
          rw [realize_sum]
          exact hw.sum_mem_convexHull _
        · intro hz
          obtain ⟨w, hw, rfl⟩ := PLDisc.exists_weight_of_mem_convexHull hz
          exact ⟨_, hw.sum_mem_convexHull place, realize_sum t w place⟩
      rw [himg]
      exact ((t.finite_toSet.image _).isCompact_convexHull ℝ).isClosed
    have hnot : z₀ ∉ K.realize x '' curveDisc s C' := by
      rintro ⟨w, hw, he⟩
      have hww := hR.isWeight_of_mem_curveDisc hs hC' hw
      have heq : w = place y := hx s hs s hs w (place y) hww hwy (by
        rw [← hz₀, ← he]
        exact ((hww.mono (x := x) fun u hu => Finset.mem_biUnion.2 ⟨s, hs, hu⟩).2).symm)
      subst heq
      exact Set.disjoint_left.1 (hR.disjoint_curveDisc hs hC' hC hne) hw
        (hcurve.superset hzero)
    exact (hclosed.isOpen_compl.eventually_mem hnot).mono fun z hz _ => hz
  filter_upwards [hneg, haway] with z hzneg hzaway hzs
  obtain ⟨hcw, hcz⟩ := hcrd z hzs
  have hΦc : ∀ γ, ∑ v ∈ s, γ v * crd z v = Φ γ z := fun γ => by
    rw [hΦ]; exact Finset.sum_congr rfl fun v hv => by simp only [crd, if_pos hv]
  have hmem : z ∈ patternSpace x P ↔ crd z ∈ curveDisc s C := by
    constructor
    · rintro ⟨w, hw, he⟩
      rw [discSpace_eq] at hw
      obtain ⟨r, hr, hw⟩ := mem_iUnion₂.1 hw
      obtain ⟨C', hC', hw'⟩ := mem_iUnion₂.1 hw
      have hww := hR.isWeight_of_mem_curveDisc hr hC' hw'
      obtain rfl : w = crd z := hx r hr s hs w (crd z) hww hcw (by
        rw [hcz, ← he]
        exact ((hww.mono (x := x) fun u hu => Finset.mem_biUnion.2 ⟨r, hr, hu⟩).2).symm)
      have hsupp : crd z ∈ P.discSpace := discSpace_eq.superset (mem_biUnion hr hw)
      obtain ⟨t, ht, hwt⟩ := mem_iUnion₂.1 hsupp
      obtain ⟨r', hr', C₂, hC₂, htC⟩ := mem_disc.1 ht
      obtain ⟨ω, hω, hωe⟩ := PLDisc.exists_weight_of_mem_convexHull hwt
      set A := {u ∈ t | ω u ≠ 0}
      have hAs : ∀ u ∈ A, u.1 ⊆ s := fun u hu v hv => by
        obtain ⟨hut, hu0⟩ := Finset.mem_filter.1 hu
        by_contra hvs
        have h0 := hcw.eq_zero v hvs
        rw [← hωe] at h0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
        exact mul_ne_zero hu0 (place_pos hv).ne' ((Finset.sum_eq_zero_iff_of_nonneg
          fun u' _ => mul_nonneg (hω.nonneg u') (place_nonneg u' v)).1 h0 u hut)
      have hAne : A.Nonempty := by
        obtain ⟨u, hu, hu0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hω.sum_eq ▸ one_ne_zero)
        exact ⟨u, Finset.mem_filter.2 ⟨hu, hu0⟩⟩
      obtain ⟨C₁, hC₁, t₁, ht₁, hA₁⟩ := hR.exists_cell_of_subset hs hr' hC₂ htC
        (Finset.filter_subset (fun u => ω u ≠ 0) t) hAs hAne
      obtain ⟨hωA, heA⟩ := hω.restrict (x := place) (Finset.filter_subset (fun u => ω u ≠ 0) t)
        fun u hu huA => by_contra fun h => huA (Finset.mem_filter.2 ⟨hu, h⟩)
      have h1 : crd z ∈ curveDisc s C₁ := by
        simp only [curveDisc, mem_iUnion]
        exact ⟨t₁, ht₁, (heA.trans hωe) ▸
          convexHull_mono (image_mono hA₁) (hωA.sum_mem_convexHull _)⟩
      by_contra hnot
      refine hzaway C₁ hC₁ (fun e => hnot (e ▸ h1)) ⟨crd z, h1, ?_⟩
      exact ((hcw.mono (x := x) fun u hu => Finset.mem_biUnion.2 ⟨s, hs, hu⟩).2).trans hcz
    · intro hc
      refine ⟨crd z, discSpace_eq.superset (mem_biUnion hs (mem_biUnion hC hc)), ?_⟩
      exact ((hcw.mono (x := x) fun u hu => Finset.mem_biUnion.2 ⟨s, hs, hu⟩).2).trans hcz
  rw [hmem, hcurve]
  simp only [mem_ofPred_eq, hΦc, Finset.forall_mem_image, Finset.exists_mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨γ, hγ, hγe⟩ := Finset.exists_mem_eq_sup' hG fun γ => Φ γ z
    refine ⟨fun γ' hγ' => h ▸ Finset.le_sup' (fun γ => Φ γ z) hγ'.1, γ, ⟨hγ, ?_⟩, hγe ▸ h⟩
    exact by_contra fun hne => (hzneg γ hγ hne).ne (hγe ▸ h)
  · rintro ⟨hle, γ, ⟨hγ, -⟩, h0⟩
    refine ⟨hcw, le_antisymm (Finset.sup'_le _ _ fun γ' hγ' => ?_)
      (h0.symm.trans_le (Finset.le_sup' (fun γ => Φ γ z) hγ))⟩
    by_cases h : Φ γ' z₀ = 0
    exacts [hle ⟨hγ', h⟩, (hzneg γ' hγ' h).le]

/-- An affine function that is negative at the end `u` and zero inside a segment is negative
before the zero and positive after it. -/
theorem apply_lineMap_neg_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →ᴬ[ℝ] ℝ) {u v : E} {τ σ : ℝ} (h0 : f (lineMap u v τ) = 0) (hu : f u < 0)
    (hv : 0 < f v) : (σ < τ → f (lineMap u v σ) < 0) ∧ (τ < σ → 0 < f (lineMap u v σ)) := by
  have e : ∀ t, f (lineMap u v t) = (1 - t) * f u + t * f v := fun t =>
    (f.toAffineMap.apply_lineMap u v t).trans (lineMap_apply_module _ _ t)
  rw [e] at h0
  exact ⟨fun h => by rw [e]; nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 (hu.trans hv))],
    fun h => by rw [e]; nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 (hu.trans hv))]⟩

/-- **An edge changes sides at a point of the pattern.** -/
theorem exists_flip (hx : K.IsEmbeddedAt x) (hR : P.IsReduced) (he : {p, q} ∈ K.edges)
    (hpq : p ≠ q) (hy : y ∈ P.pts) (hye : y.1 = {p, q})
    (hint : K.realize x (place y) ∈ interior (⋃ s ∈ K.tets, convexHull ℝ (x '' (s : Set V))))
    {I O : Set (EuclideanSpace ℝ (Fin 3))} (hI : IsOpen I) (hO : IsOpen O) (hd : Disjoint I O)
    (hcov : (patternSpace x P)ᶜ ⊆ I ∪ O) (hIS : patternSpace x P ⊆ closure I)
    (hOS : patternSpace x P ⊆ closure O) (hmiss : Disjoint (I ∪ O) (patternSpace x P)) :
    ∃ δ > 0, ∀ u ∈ Ioo (place y q - δ) (place y q), ∀ v ∈ Ioo (place y q) (place y q + δ),
      ¬(lineMap (x p) (x q) u ∈ I ↔ lineMap (x p) (x q) v ∈ I) := by
  classical
  obtain ⟨hz, hτ⟩ := realize_place_eq (x := x) he hpq hy hye
  set τ := place y q
  set z₀ := K.realize x (place y)
  have hz₀S : z₀ ∈ patternSpace x P :=
    ((patternSpace_inter_edge hx hR he).superset ⟨y, ⟨hy, hye⟩, rfl⟩).1
  have hnear : ∀ᶠ z in 𝓝 z₀, ∀ s ∈ K.tets, ¬{p, q} ⊆ s → z ∉ convexHull ℝ (x '' (s : Set V)) := by
    refine (Finset.eventually_all _).2 fun s hs => ?_
    by_cases hes : {p, q} ⊆ s
    · exact Filter.Eventually.of_forall fun z h => absurd hes h
    · refine ((((s.finite_toSet.image x).isCompact_convexHull ℝ).isClosed.isOpen_compl
        ).eventually_mem fun h => hes (subset_of_lineMap_mem hx he hpq hτ hs (hz ▸ h))).mono
        fun z hz _ => hz
  have : Nonempty V := ⟨p⟩
  choose! a b hab F hF hloc using fun s (hs : s ∈ K.tets) (hes : {p, q} ⊆ s) =>
    exists_local_forms hx hR hs hpq hes hy hye
  have hall : ∀ᶠ z in 𝓝 z₀, ∀ s ∈ K.tets, {p, q} ⊆ s → z ∈ convexHull ℝ (x '' (s : Set V)) →
      (z ∈ patternSpace x P ↔ (∀ f ∈ F s, f z ≤ 0) ∧ ∃ f ∈ F s, f z = 0) := by
    refine (Finset.eventually_all _).2 fun s hs => ?_
    by_cases hes : {p, q} ⊆ s
    · exact (hloc s hs hes).mono fun z hz _ => hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hes
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hnear.and hall).and (isOpen_interior.eventually_mem hint))
  have hline : ContinuousAt (fun t : ℝ => lineMap (x p) (x q) t) τ :=
    lineMap_continuous.continuousAt
  obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.1 hline ρ hρ
  refine ⟨min δ (min τ (1 - τ)), lt_min hδ (lt_min hτ.1 (sub_pos.2 hτ.2)), fun u hu v hv => ?_⟩
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  have hmin := min_le_left δ (min τ (1 - τ))
  have hminτ := (min_le_right δ (min τ (1 - τ))).trans (min_le_left τ (1 - τ))
  have hminτ' := (min_le_right δ (min τ (1 - τ))).trans (min_le_right τ (1 - τ))
  set zu := lineMap (x p) (x q) u
  set zv := lineMap (x p) (x q) v
  have hzu : zu ∈ ball z₀ ρ := by
    rw [hz]
    exact hδball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hzv : zv ∈ ball z₀ ρ := by
    rw [hz]
    exact hδball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hedge : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ s : Finset V, {p, q} ⊆ s →
      lineMap (x p) (x q) t ∈ convexHull ℝ (x '' (s : Set V)) := fun t h0 h1 s hes =>
    (convex_convexHull ℝ _).lineMap_mem
      (subset_convexHull ℝ _ (mem_image_of_mem x (Finset.mem_coe.2 (hes (by simp)))))
      (subset_convexHull ℝ _ (mem_image_of_mem x (Finset.mem_coe.2 (hes (by simp))))) ⟨h0, h1⟩
  -- every point of the ball off the surface is joined off it to one of the two points
  have hjoin : ∀ w ∈ ball z₀ ρ, w ∉ patternSpace x P →
      segment ℝ w zu ⊆ (patternSpace x P)ᶜ ∨ segment ℝ w zv ⊆ (patternSpace x P)ᶜ := by
    intro w hw hwS
    obtain ⟨⟨hwnear, hwall⟩, hwint⟩ := hball w hw
    obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 (interior_subset hwint)
    have hes : {p, q} ⊆ s := by_contra fun h => hwnear s hs h hws
    have hzus := hedge u (by linarith) (by linarith [hτ.2]) s hes
    have hzvs := hedge v (by linarith [hτ.1]) (by linarith) s hes
    have hsign : ∀ f ∈ F s, (a s = p → f zu < 0 ∧ 0 < f zv) ∧ (a s = q → 0 < f zu ∧ f zv < 0) := by
      intro f hf
      obtain ⟨h0, ha, hb⟩ := hF s hs hes f hf
      change f z₀ = 0 at h0
      rw [hz] at h0
      rcases hab s hs hes with ⟨ea, eb⟩ | ⟨ea, eb⟩
      · rw [ea] at ha
        rw [eb] at hb
        have h := fun σ => apply_lineMap_neg_pos f (σ := σ) h0 ha hb
        exact ⟨fun _ => ⟨(h u).1 hu2, (h v).2 hv1⟩, fun e => absurd (ea.symm.trans e) hpq⟩
      · rw [ea] at ha
        rw [eb] at hb
        have h : ∀ σ, (σ < τ → 0 < f (lineMap (x p) (x q) σ)) ∧
            (τ < σ → f (lineMap (x p) (x q) σ) < 0) := fun σ => by
          rw [← lineMap_apply_one_sub] at h0
          have := apply_lineMap_neg_pos f (σ := 1 - σ) h0 ha hb
          rw [lineMap_apply_one_sub] at this
          exact ⟨fun hσ => this.2 (by linarith), fun hσ => this.1 (by linarith)⟩
        exact ⟨fun e => absurd (ea.symm.trans e) hpq.symm, fun _ => ⟨(h u).1 hu2, (h v).2 hv1⟩⟩
    have hconv : ∀ z' ∈ ball z₀ ρ, z' ∈ convexHull ℝ (x '' (s : Set V)) →
        ∀ z ∈ segment ℝ w z', z ∈ ball z₀ ρ ∧
          z ∈ convexHull ℝ (x '' (s : Set V)) := fun z' hz' hz's z hzseg =>
      ⟨(convex_ball z₀ ρ).segment_subset hw hz' hzseg,
        (convex_convexHull ℝ _).segment_subset hws hz's hzseg⟩
    have hmid : ∀ (f : EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ) (C : Set ℝ), Convex ℝ C →
        ∀ z', f w ∈ C → f z' ∈ C → ∀ z ∈ segment ℝ w z', f z ∈ C :=
      fun f C hC z' h1 h2 z hzseg => hC.segment_subset h1 h2
        ((image_segment ℝ f.toAffineMap w z').subset (mem_image_of_mem _ hzseg))
    rcases em (∀ f ∈ F s, f w < 0) with hneg | hneg
    · -- negative side: towards the end `a`
      have key : ∀ z', z' ∈ ball z₀ ρ → z' ∈ convexHull ℝ (x '' (s : Set V)) →
          (∀ f ∈ F s, f z' < 0) → segment ℝ w z' ⊆ (patternSpace x P)ᶜ := by
        intro z' hz' hz's hneg' z hzseg hzS
        obtain ⟨hzb, hzs⟩ := hconv z' hz' hz's z hzseg
        obtain ⟨-, f, hf, hf0⟩ := ((hball z hzb).1.2 s hs hes hzs).1 hzS
        exact (hmid f (Iio 0) (convex_Iio 0) z' (hneg f hf) (hneg' f hf) z hzseg).ne hf0
      rcases hab s hs hes with ⟨ea, -⟩ | ⟨ea, -⟩
      · exact Or.inl (key zu hzu hzus fun f hf => ((hsign f hf).1 ea).1)
      · exact Or.inr (key zv hzv hzvs fun f hf => ((hsign f hf).2 ea).2)
    · push Not at hneg
      obtain ⟨f, hf, hfw⟩ := hneg
      obtain ⟨f, hf, hfw⟩ : ∃ f ∈ F s, 0 < f w := by
        by_contra! h
        exact hwS ((hwall s hs hes hws).2 ⟨h, f, hf, le_antisymm (h f hf) hfw⟩)
      have key : ∀ z', z' ∈ ball z₀ ρ → z' ∈ convexHull ℝ (x '' (s : Set V)) →
          0 < f z' → segment ℝ w z' ⊆ (patternSpace x P)ᶜ := by
        intro z' hz' hz's hpos z hzseg hzS
        obtain ⟨hzb, hzs⟩ := hconv z' hz' hz's z hzseg
        exact (((hball z hzb).1.2 s hs hes hzs).1 hzS).1 f hf |>.not_gt
          (hmid f (Ioi 0) (convex_Ioi 0) z' hfw hpos z hzseg)
      rcases hab s hs hes with ⟨ea, -⟩ | ⟨ea, -⟩
      · exact Or.inr (key zv hzv hzvs ((hsign f hf).1 ea).2)
      · exact Or.inl (key zu hzu hzus ((hsign f hf).2 ea).1)
  obtain ⟨i, hiball, hiI⟩ := mem_closure_iff.1 (hIS hz₀S) _ isOpen_ball (mem_ball_self hρ)
  obtain ⟨o, hoball, hoO⟩ := mem_closure_iff.1 (hOS hz₀S) _ isOpen_ball (mem_ball_self hρ)
  have hside : ∀ (W W' : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3)),
      IsOpen W → IsOpen W' → Disjoint W W' → (patternSpace x P)ᶜ ⊆ W ∪ W' →
      Disjoint W (patternSpace x P) → w ∈ ball z₀ ρ → w ∈ W → zu ∈ W ∨ zv ∈ W := by
    intro W W' w hW hW' hWd hWc hWm hw hwW
    refine (hjoin w hw fun h => Set.disjoint_left.1 hWm hwW h).imp (fun h => ?_) fun h => ?_
    all_goals
      exact (convex_segment _ _).isPreconnected.subset_left_of_subset_union hW hW' hWd
        (h.trans hWc) ⟨w, left_mem_segment ℝ _ _, hwW⟩ (right_mem_segment ℝ _ _)
  have h1 := hside I O i hI hO hd hcov (disjoint_union_left.1 hmiss).1 hiball hiI
  have h2 := hside O I o hO hI hd.symm (hcov.trans (union_comm I O).subset)
    (disjoint_union_left.1 hmiss).2 hoball hoO
  have hno : ∀ z, z ∈ O → z ∉ I := fun z hzO hzI => Set.disjoint_left.1 hd hzI hzO
  rintro hiff
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  exacts [hno _ h2 h1, hno _ h2 (hiff.1 h1), hno _ h2 (hiff.2 h1), hno _ h2 h1]

/-- **Parity across a pattern sphere.**  When the complement of the placed surface is two open
sets with the surface in both closures, the ends of an edge through the interior lie in one of
them exactly when the edge carries evenly many points of the pattern. -/
theorem mem_iff_mem_iff_even_count (hx : K.IsEmbeddedAt x) (hR : P.IsReduced)
    (he : {p, q} ∈ K.edges) (hpq : p ≠ q)
    (hint : ∀ y ∈ P.pts, y.1 = {p, q} →
      K.realize x (place y) ∈ interior (⋃ s ∈ K.tets, convexHull ℝ (x '' (s : Set V))))
    {I O : Set (EuclideanSpace ℝ (Fin 3))} (hI : IsOpen I) (hO : IsOpen O) (hd : Disjoint I O)
    (hun : I ∪ O = (patternSpace x P)ᶜ) (hIS : patternSpace x P ⊆ closure I)
    (hOS : patternSpace x P ⊆ closure O) :
    (x p ∈ I ↔ x q ∈ I) ↔ Even (P.count {p, q}) := by
  classical
  set A := ({y ∈ P.pts | y.1 = {p, q}}).image fun y => place y q
  have hedge : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      lineMap (x p) (x q) t ∈ convexHull ℝ (x '' (({p, q} : Finset V) : Set V)) := fun t ht =>
    (convex_convexHull ℝ _).lineMap_mem
      (subset_convexHull ℝ _ (mem_image_of_mem x (by simp)))
      (subset_convexHull ℝ _ (mem_image_of_mem x (by simp))) ht
  obtain ⟨s, hs, hes, -⟩ := K.mem_edges.1 he
  have hxne : x p ≠ x q := fun h => hpq <| by
    have := congrFun (hx s hs s hs (Pi.single p 1) (Pi.single q 1)
      (PLDisc.IsWeight.single (hes (by simp))) (PLDisc.IsWeight.single (hes (by simp))) (by
        rw [Finset.sum_eq_single_of_mem p (hes (by simp)) (fun u _ hu => by simp [hu]),
          Finset.sum_eq_single_of_mem q (hes (by simp)) (fun u _ hu => by simp [hu])]
        simp [h])) p
    by_contra hne
    simp [hne] at this
  have hkey := iff_iff_even_card (Q := fun t => lineMap (x p) (x q) t ∈ I) A zero_le_one
    (fun m hm => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hm
      obtain ⟨hy, hye⟩ := Finset.mem_filter.1 hy
      exact (realize_place_eq (x := x) he hpq hy hye).2)
    (fun u v hu huv hv hfree => by
      have hS : lineMap (x p) (x q) '' Icc u v ⊆ I ∪ O := by
        rw [hun]
        rintro _ ⟨t, ht, rfl⟩ htS
        obtain ⟨y, ⟨hy, hye⟩, hyt⟩ := (patternSpace_inter_edge hx hR he).subset
          ⟨htS, hedge t ⟨hu.trans ht.1, ht.2.trans hv⟩⟩
        refine hfree (place y q) (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hy, hye⟩)) ?_
        have h := (realize_place_eq (x := x) he hpq hy hye).1.symm.trans hyt
        rwa [lineMap_injective ℝ hxne h]
      have hconn : IsPreconnected (lineMap (x p) (x q) '' Icc u v) :=
        isPreconnected_Icc.image _ lineMap_continuous.continuousOn
      constructor <;> intro h
      · exact hconn.subset_left_of_subset_union hI hO hd hS
          ⟨_, mem_image_of_mem _ (left_mem_Icc.2 huv), h⟩ (mem_image_of_mem _ (right_mem_Icc.2 huv))
      · exact hconn.subset_left_of_subset_union hI hO hd hS
          ⟨_, mem_image_of_mem _ (right_mem_Icc.2 huv), h⟩
            (mem_image_of_mem _ (left_mem_Icc.2 huv)))
    (fun m hm => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hm
      obtain ⟨hy, hye⟩ := Finset.mem_filter.1 hy
      exact exists_flip hx hR he hpq hy hye (hint y hy hye) hI hO hd hun.superset hIS hOS
        (hun ▸ disjoint_compl_left))
  simp only [lineMap_apply_zero, lineMap_apply_one] at hkey
  rw [hkey, Finset.card_image_of_injOn ?_]
  · rfl
  intro y hy y' hy' hyy
  obtain ⟨hy, hye⟩ := Finset.mem_filter.1 hy
  obtain ⟨hy', hye'⟩ := Finset.mem_filter.1 hy'
  have hv : ∀ {u : Finset V × ℤ}, u ∈ P.pts → u ∈ vertices P.disc := fun {u} hu => by
    obtain ⟨r, hr, hur, -⟩ := K.mem_edges.1 (P.mem_edges u hu)
    obtain ⟨C, hC, -, t, ht, hut⟩ := exists_cell_of_pts hR hr hu hur
    exact mem_vertices.2 ⟨t, mem_disc.2 ⟨r, hr, C, hC, ht⟩, hut⟩
  refine (hR.isEmbedded_disc hx).injOn (hv hy) (hv hy') ?_
  show K.realize x (place y) = K.realize x (place y')
  rw [(realize_place_eq (x := x) he hpq hy hye).1, (realize_place_eq (x := x) he hpq hy' hye').1]
  exact congrArg _ hyy

end LowDimensionalTopology.Tower

/-
Complexes presenting the product of a stratified polyhedron with an interval.
-/
import Canon.Lemmas.DefectTQFT.Bord.Map

/-!
# Products with an interval

* `DefectTQFT.StratifiedComplex.IsProduct`: vertices placed in `(ℕ → ℝ) × ℝ` present a complex as
  the product of `M` with an interval, with its strata and orientations.
* `IsProduct.union`, `IsProduct.map`: stacking and renaming.
* `IsProduct.exists_iso`: two presentations of one product are isomorphic relative to both ends.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The rows are the points at which `g` puts the vertices of `s`, in the coordinates of `u` and
the height. -/
def productFrame (g : ℕ → (ℕ → ℝ) × ℝ) {k : ℕ} (s : Finset ℕ) (hs : s.card = k + 1) (u : Finset ℕ)
    (hu : u.card = k) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun r j => (Fin.snoc (fun l => (g (s.orderEmbOfFin hs r)).1 (u.orderEmbOfFin hu l))
    (g (s.orderEmbOfFin hs r)).2 : Fin (k + 1) → ℝ) j

/-- The vertices of `W` sit at `g` so that `W` becomes the product of `M` with `[a, b]`, its strata
those of `M` times the interval, the interval last; `i` and `o` are the two ends. -/
structure IsProduct (M : StratifiedComplex L (c + 1)) (W : StratifiedComplex L c) (i o : ℕ → ℕ)
    (g : ℕ → (ℕ → ℝ) × ℝ) (a b : ℝ) : Prop where
  injective : Function.Injective (evalAt W g)
  range_eq : range (evalAt W g) = M.points ×ˢ Icc a b
  labelAt_eq : ∀ (x : W.Space) (y : M.Space), (evalAt W g x).1 = y.1 →
    W.labelAt x = M.labelAt y
  frame_pos : ∀ (s : Finset ℕ) (k : ℕ) (hs : s.card = k + 1), W.IsTop s →
    ∃ (u : Finset ℕ) (hu : u.card = k), (∀ p ∈ s, ∀ v ∉ u, (g p).1 v = 0) ∧
      0 < ((M.orient u : ℤ) : ℝ) * ((W.orient s : ℤ) : ℝ) * (productFrame g s hs u hu).det
  left_apply : ∀ v ∈ M.vertices, i v ∈ W.vertices ∧ g (i v) = (Pi.single v 1, a)
  right_apply : ∀ v ∈ M.vertices, o v ∈ W.vertices ∧ g (o v) = (Pi.single v 1, b)
  exists_left : ∀ p ∈ W.vertices, (g p).2 = a → ∃ v ∈ M.vertices, i v = p
  exists_right : ∀ p ∈ W.vertices, (g p).2 = b → ∃ v ∈ M.vertices, o v = p

namespace IsProduct

variable {M : StratifiedComplex L (c + 1)} {W W' : StratifiedComplex L c} {i o i' o' : ℕ → ℕ}
  {g g' : ℕ → (ℕ → ℝ) × ℝ} {a b d : ℝ}

theorem snd_evalAt (x : W.Space) : (evalAt W g x).2 = ∑ p ∈ W.vertexFinset, x.1 p * (g p).2 := by
  simp [evalAt, Prod.snd_sum]

theorem fst_evalAt (x : W.Space) (v : ℕ) :
    (evalAt W g x).1 v = ∑ p ∈ W.vertexFinset, x.1 p * (g p).1 v := by
  simp [evalAt, Prod.fst_sum]

theorem vertex_snd_mem (h : IsProduct M W i o g a b) {p : ℕ} (hp : p ∈ W.vertices) :
    (g p).2 ∈ Icc a b := by
  classical
  have hpV : p ∈ W.vertexFinset := mem_vertexFinset.2 hp
  let x : W.Space := ⟨Pi.single p 1, mem_points_of_mem_faces (s := {p}) hp
    (fun v => by by_cases hv : v = p <;> simp [hv])
    (fun v hv => by simp [Finset.notMem_singleton.1 hv]) (by simp)⟩
  have hx : evalAt W g x = g p := by
    rw [evalAt, Finset.sum_eq_single_of_mem p hpV fun q _ hq => by simp [x, hq]]
    simp [x]
  have := h.range_eq.subset (mem_range_self x)
  exact hx ▸ this.2

/-- A point at an extreme height is carried by the vertices of the end, with the coordinates of
its projection. -/
theorem apply_of_snd_eq {e : ℕ → ℕ} {r : ℝ}
    (he : ∀ v ∈ M.vertices, e v ∈ W.vertices ∧ g (e v) = (Pi.single v 1, r))
    (hex : ∀ p ∈ W.vertices, (g p).2 = r → ∃ v ∈ M.vertices, e v = p)
    (hside : (∀ p ∈ W.vertices, r ≤ (g p).2) ∨ ∀ p ∈ W.vertices, (g p).2 ≤ r)
    (x : W.Space) (hx : (evalAt W g x).2 = r) (p : ℕ) :
    x.1 p = ∑ v ∈ M.vertexFinset.filter (e · = p), (evalAt W g x).1 v := by
  classical
  have hzero : ∀ q ∈ W.vertexFinset, x.1 q ≠ 0 → ∃ v ∈ M.vertices, e v = q := by
    intro q hq hxq
    refine hex q (mem_vertexFinset.1 hq) ?_
    have hsum : ∑ q ∈ W.vertexFinset, x.1 q * ((g q).2 - r) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [x.2.2.2.2, one_mul, ← snd_evalAt, hx, sub_self]
    have hterm : x.1 q * ((g q).2 - r) = 0 := by
      rcases hside with h | h
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun q' hq' =>
          mul_nonneg (x.2.1 q') (sub_nonneg.2 (h q' (mem_vertexFinset.1 hq')))).1 hsum q hq
      · exact (Finset.sum_eq_zero_iff_of_nonpos fun q' hq' => mul_nonpos_of_nonneg_of_nonpos
          (x.2.1 q') (sub_nonpos.2 (h q' (mem_vertexFinset.1 hq')))).1 hsum q hq
    exact sub_eq_zero.1 ((mul_eq_zero.1 hterm).resolve_left hxq)
  have hinj : InjOn e M.vertices := fun v hv w hw h => by
    have := congrFun (congrArg Prod.fst ((he v hv).2.symm.trans (h ▸ (he w hw).2))) v
    by_contra hvw
    simp [hvw] at this
  by_cases hp : ∃ v ∈ M.vertices, e v = p
  · obtain ⟨v, hv, rfl⟩ := hp
    rw [Finset.sum_filter, Finset.sum_eq_single_of_mem v (mem_vertexFinset.2 hv) fun w hw hwv =>
      if_neg fun hwe => hwv (hinj (mem_vertexFinset.1 hw) hv hwe), if_pos rfl, fst_evalAt,
      Finset.sum_eq_single_of_mem (e v) (mem_vertexFinset.2 (he v hv).1) fun q hq hqv => ?_]
    · simp [(he v hv).2]
    · by_cases hxq : x.1 q = 0
      · simp [hxq]
      · obtain ⟨w, hw, rfl⟩ := hzero q hq hxq
        have hwv : w ≠ v := fun hwv => hqv (hwv ▸ rfl)
        simp [(he w hw).2, hwv.symm]
  · rw [Finset.sum_eq_zero fun v hv => (hp ⟨v, mem_vertexFinset.1 (Finset.mem_filter.1 hv).1,
      (Finset.mem_filter.1 hv).2⟩).elim]
    by_contra hxp
    exact hp (hzero p (by
      by_contra hpV
      exact hxp (x.2.2.1 p hpV)) hxp)

theorem left_side (h : IsProduct M W i o g a b) :
    (∀ p ∈ W.vertices, a ≤ (g p).2) ∨ ∀ p ∈ W.vertices, (g p).2 ≤ a :=
  Or.inl fun _ hp => (h.vertex_snd_mem hp).1

theorem right_side (h : IsProduct M W i o g a b) :
    (∀ p ∈ W.vertices, b ≤ (g p).2) ∨ ∀ p ∈ W.vertices, (g p).2 ≤ b :=
  Or.inr fun _ hp => (h.vertex_snd_mem hp).2

/-- The point over a point of `M` at an end. -/
theorem exists_end {e : ℕ → ℕ} {r : ℝ} (h : IsProduct M W i o g a b) (hr : r ∈ Icc a b)
    (he : ∀ v ∈ M.vertices, e v ∈ W.vertices ∧ g (e v) = (Pi.single v 1, r))
    (hex : ∀ p ∈ W.vertices, (g p).2 = r → ∃ v ∈ M.vertices, e v = p)
    (hside : (∀ p ∈ W.vertices, r ≤ (g p).2) ∨ ∀ p ∈ W.vertices, (g p).2 ≤ r)
    {s : Finset ℕ} (hs : s ∈ M.faces) (w : ℕ → ℝ) (h0 : ∀ v, 0 ≤ w v)
    (h1 : ∑ v ∈ s, w v = 1) :
    ∃ x : W.Space, x.1 = markPoint e s w ∧
      evalAt W g x = (fun v => if v ∈ s then w v else 0, r) := by
  classical
  have hy : (fun v => if v ∈ s then w v else 0) ∈ M.points :=
    mem_points_of_mem_faces hs (fun v => by split_ifs; exacts [h0 v, le_rfl])
      (fun v hv => if_neg hv) ((Finset.sum_congr rfl fun v hv => if_pos hv).trans h1)
  obtain ⟨x, hx⟩ := h.range_eq.symm.subset (mk_mem_prod hy hr)
  refine ⟨x, funext fun p => ?_, hx⟩
  rw [apply_of_snd_eq he hex hside x (by rw [hx]) p, hx, markPoint, ← Finset.sum_filter,
    Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨subset_vertexFinset hs h.1, h.2, h.1⟩⟩

/-- Two presentations of the same product are isomorphic by a map that is the identity on both
ends. -/
theorem exists_iso (hab : a ≤ b) (h : IsProduct M W i o g a b)
    (h' : IsProduct M W' i' o' g' a b) :
    ∃ e : Iso W W', e.Fixes M.faces i i' ∧ e.Fixes M.faces o o' := by
  classical
  have hlab : ∀ x y, evalAt W g x = evalAt W' g' y → W'.labelAt y = W.labelAt x := fun x y hxy => by
    have hy : (evalAt W g x).1 ∈ M.points := (h.range_eq.subset (mem_range_self x)).1
    rw [h.labelAt_eq x ⟨_, hy⟩ rfl, h'.labelAt_eq y ⟨_, hy⟩ (by rw [← hxy])]
  have horient : ∀ (s t : Finset ℕ) (k : ℕ) (hs : s.card = k) (ht : t.card = k)
      (A : Matrix (Fin k) (Fin k) ℝ), W.IsTop s → W'.IsTop t → A.det ≠ 0 →
      (∀ r, ∑ j, A r j = 1) →
      (∀ r, g' (t.orderEmbOfFin ht r) = ∑ j, A r j • g (s.orderEmbOfFin hs j)) →
      0 < ((W.orient s : ℤ) : ℝ) * ((W'.orient t : ℤ) : ℝ) * A.det := by
    intro s t k hs ht A hsT htT _ _ hA
    obtain ⟨σ, hσ, -⟩ := id hsT
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 :=
      Nat.exists_eq_add_of_le' (hs ▸ Finset.card_pos.2 (nonempty_of_mem_faces
        (mem_faces.2 (show (W.label s).isSome by rw [hσ]; rfl))))
    obtain ⟨u, hu, hgu, hpos⟩ := h.frame_pos s k hs hsT
    obtain ⟨u', hu', hgu', hpos'⟩ := h'.frame_pos t k ht htT
    have hsub : u' ⊆ u := fun v hv => by
      obtain ⟨l, rfl⟩ : ∃ l, u'.orderEmbOfFin hu' l = v :=
        Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hv)
      by_contra hvu
      refine hpos'.ne' (mul_eq_zero_of_right _ (Matrix.det_eq_zero_of_column_eq_zero l.castSucc
        fun r => ?_))
      simp [productFrame, hA r, Prod.fst_sum, hgu _ (s.orderEmbOfFin_mem hs _) _ hvu]
    obtain rfl : u' = u := Finset.eq_of_subset_of_card_le hsub (hu.trans hu'.symm).le
    have hmul : productFrame g' t ht u' hu' = A * productFrame g s hs u' hu := by
      ext r j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp [productFrame, Matrix.mul_apply, hA r, Prod.snd_sum]
      · simp [productFrame, Matrix.mul_apply, hA r, Prod.fst_sum]
    rw [hmul, Matrix.det_mul] at hpos'
    have hq : (productFrame g s hs u' hu).det ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hpos
      exact hpos.false
    have := mul_pos hpos hpos'
    rcases Int.units_eq_one_or (M.orient u') with h1 | h1 <;> rw [h1] at this <;>
      push_cast at this <;>
      exact pos_of_mul_pos_left (b := (productFrame g s hs u' hu).det *
        (productFrame g s hs u' hu).det) (by linarith) (mul_self_nonneg _)
  let e := isoOfEmbeddings W W' g g' h.injective h'.injective
    (h.range_eq.trans h'.range_eq.symm) hlab horient
  have key : ∀ {f f' : ℕ → ℕ} {r : ℝ},
      (∀ (s : Finset ℕ), s ∈ M.faces → ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
        ∃ x : W.Space, x.1 = markPoint f s w ∧
          evalAt W g x = (fun v => if v ∈ s then w v else 0, r)) →
      (∀ (s : Finset ℕ), s ∈ M.faces → ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
        ∃ x : W'.Space, x.1 = markPoint f' s w ∧
          evalAt W' g' x = (fun v => if v ∈ s then w v else 0, r)) →
      e.Fixes M.faces f f' := by
    intro f f' r hf hf' s hs w h0 h1
    obtain ⟨x, hx, hgx⟩ := hf s hs w h0 h1
    obtain ⟨y, hy, hgy⟩ := hf' s hs w h0 h1
    refine ⟨x, hx, ?_⟩
    have hey : e.toHomeomorph x = y :=
      h'.injective ((evalAt_isoOfEmbeddings _ _ _ _ _ _ _ _ _ x).trans (hgx.trans hgy.symm))
    rw [hey, hy]
  exact ⟨e,
    key (fun s hs => h.exists_end (left_mem_Icc.2 hab) h.left_apply h.exists_left h.left_side hs)
      fun s hs => h'.exists_end (left_mem_Icc.2 hab) h'.left_apply h'.exists_left h'.left_side hs,
    key (fun s hs => h.exists_end (right_mem_Icc.2 hab) h.right_apply h.exists_right h.right_side
        hs)
      fun s hs => h'.exists_end (right_mem_Icc.2 hab) h'.right_apply h'.exists_right h'.right_side
        hs⟩

/-- Renaming the vertices keeps a presentation. -/
theorem map {f : ℕ → ℕ} (hf : InjOn f W.vertices) (h : IsProduct M W i o (g ∘ f) a b) :
    IsProduct M (W.map f) (f ∘ i) (f ∘ o) g a b where
  injective z z' hz := by
    obtain ⟨x, rfl⟩ := pushPoint_surjective hf z
    obtain ⟨x', rfl⟩ := pushPoint_surjective hf z'
    rw [evalAt_pushPoint, evalAt_pushPoint] at hz
    rw [h.injective hz]
  range_eq := by
    rw [← h.range_eq]
    refine subset_antisymm (range_subset_iff.2 fun z => ?_) (range_subset_iff.2 fun x => ?_)
    · obtain ⟨x, rfl⟩ := pushPoint_surjective hf z
      exact ⟨x, (evalAt_pushPoint hf g x).symm⟩
    · exact ⟨pushPoint hf x, evalAt_pushPoint hf g x⟩
  labelAt_eq z y hz := by
    obtain ⟨x, rfl⟩ := pushPoint_surjective hf z
    rw [evalAt_pushPoint] at hz
    rw [labelAt_pushPoint, h.labelAt_eq x y hz]
  frame_pos t k ht htT := by
    obtain ⟨s, hsT, hsV, rfl, hcard, ho⟩ := exists_of_isTop_map hf htT
    obtain ⟨u, hu, hgu, hpos⟩ := h.frame_pos s k (hcard.trans ht) hsT
    refine ⟨u, hu, fun p hp => ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact hgu q hq
    · have hinj : InjOn f s := hf.mono fun v hv => mem_vertexFinset.1 (hsV hv)
      have hdet : (productFrame (g ∘ f) s (hcard.trans ht) u hu).det =
          ((relabelSign f s : ℤ) : ℝ) * (productFrame g (s.image f) ht u hu).det :=
        det_of_relabel hinj (hcard.trans ht) ht fun p j =>
          (Fin.snoc (fun l => (g p).1 (u.orderEmbOfFin hu l)) (g p).2 : Fin (k + 1) → ℝ) j
      rw [hdet] at hpos
      rw [ho]
      push_cast
      calc (0 : ℝ) < _ := hpos
        _ = _ := by ring
  left_apply v hv := ⟨mem_vertexFinset.1 (vertexFinset_map hf ▸
    Finset.mem_image_of_mem f (mem_vertexFinset.2 (h.left_apply v hv).1)), (h.left_apply v hv).2⟩
  right_apply v hv := ⟨mem_vertexFinset.1 (vertexFinset_map hf ▸
    Finset.mem_image_of_mem f (mem_vertexFinset.2 (h.right_apply v hv).1)), (h.right_apply v hv).2⟩
  exists_left p hp hpa := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (vertexFinset_map hf ▸ mem_vertexFinset.2 hp)
    obtain ⟨v, hv, rfl⟩ := h.exists_left q (mem_vertexFinset.1 hq) hpa
    exact ⟨v, hv, rfl⟩
  exists_right p hp hpb := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (vertexFinset_map hf ▸ mem_vertexFinset.2 hp)
    obtain ⟨v, hv, rfl⟩ := h.exists_right q (mem_vertexFinset.1 hq) hpb
    exact ⟨v, hv, rfl⟩

theorem mem_vertices_union {v : ℕ} :
    v ∈ (W.union W').vertices ↔ v ∈ W.vertices ∨ v ∈ W'.vertices := by
  change ((W.label {v}).or (W'.label {v})).isSome ↔ (W.label {v}).isSome ∨ (W'.label {v}).isSome
  simp

theorem sum_union_eq (x : ℕ → ℝ) {V : Type*} [AddCommGroup V] [Module ℝ V] (g : ℕ → V)
    (hW : W.vertexFinset ⊆ W'.vertexFinset) (hx : ∀ v ∉ W.vertexFinset, x v = 0) :
    ∑ v ∈ W'.vertexFinset, x v • g v = ∑ v ∈ W.vertexFinset, x v • g v :=
  (Finset.sum_subset hW fun v _ hv => by rw [hx v hv, zero_smul]).symm

/-- A point of a subcomplex is one of the complex. -/
theorem mem_points_of_subset (hW : W.faces ⊆ W'.faces) (x : W.Space) :
    x.1 ∈ W'.points :=
  mem_points_of_mem_faces (hW x.2.2.2.1) x.2.1
    (fun _ hv => eq_zero_of_support_subset x subset_rfl hv)
    (sum_eq_one W x (Finset.filter_subset _ _) subset_rfl)

/-- Stacking two presentations along a common end. -/
theorem union (hab : a < b) (hbd : b < d) (h : IsProduct M W i o g a b)
    (h' : IsProduct M W' o o' g b d) : IsProduct M (W.union W') i o' g a d := by
  classical
  have hl : W.faces ⊆ (W.union W').faces := fun s hs => by
    change ((W.label s).or (W'.label s)).isSome
    simp [mem_faces.1 hs]
  have hr : W'.faces ⊆ (W.union W').faces := fun s hs => by
    change ((W.label s).or (W'.label s)).isSome
    simp [mem_faces.1 hs]
  have hlV : W.vertexFinset ⊆ (W.union W').vertexFinset := fun v hv =>
    mem_vertexFinset.2 (mem_vertices_union.2 (Or.inl (mem_vertexFinset.1 hv)))
  have hrV : W'.vertexFinset ⊆ (W.union W').vertexFinset := fun v hv =>
    mem_vertexFinset.2 (mem_vertices_union.2 (Or.inr (mem_vertexFinset.1 hv)))
  have hsplit : ∀ z : (W.union W').Space,
      (∃ x : W.Space, x.1 = z.1 ∧ evalAt W g x = evalAt (W.union W') g z) ∨
        ∃ x : W'.Space, x.1 = z.1 ∧ evalAt W' g x = evalAt (W.union W') g z := by
    intro z
    have hz : ((W.label ((W.union W').support z.1)).or
        (W'.label ((W.union W').support z.1))).isSome := z.2.2.2.1
    simp only [Option.isSome_or, Bool.or_eq_true] at hz
    rcases hz with hz | hz
    · refine Or.inl ⟨⟨z.1, mem_points_of_mem_faces hz z.2.1
        (fun v hv => eq_zero_of_support_subset z subset_rfl hv)
        (sum_eq_one _ z (Finset.filter_subset _ _) subset_rfl)⟩, rfl, ?_⟩
      exact (sum_union_eq z.1 g hlV fun v hv => eq_zero_of_support_subset z subset_rfl
        fun hv' => hv (subset_vertexFinset (P := W) hz hv')).symm
    · refine Or.inr ⟨⟨z.1, mem_points_of_mem_faces hz z.2.1
        (fun v hv => eq_zero_of_support_subset z subset_rfl hv)
        (sum_eq_one _ z (Finset.filter_subset _ _) subset_rfl)⟩, rfl, ?_⟩
      exact (sum_union_eq z.1 g hrV fun v hv => eq_zero_of_support_subset z subset_rfl
        fun hv' => hv (subset_vertexFinset (P := W') hz hv')).symm
  have hlx : ∀ x : W.Space, evalAt (W.union W') g ⟨x.1, mem_points_of_subset hl x⟩ = evalAt W g x :=
    fun x => sum_union_eq x.1 g hlV x.2.2.1
  have hrx : ∀ x : W'.Space,
      evalAt (W.union W') g ⟨x.1, mem_points_of_subset hr x⟩ = evalAt W' g x :=
    fun x => sum_union_eq x.1 g hrV x.2.2.1
  have hcommon : ∀ (x : W.Space) (x' : W'.Space), evalAt W g x = evalAt W' g x' → x.1 = x'.1 := by
    intro x x' he
    have hx := (h.range_eq.subset (mem_range_self x)).2
    have hx' := (h'.range_eq.subset (mem_range_self x')).2
    rw [← he] at hx'
    have hxb : (evalAt W g x).2 = b := le_antisymm hx.2 hx'.1
    funext p
    rw [apply_of_snd_eq h.right_apply h.exists_right h.right_side x hxb p,
      apply_of_snd_eq h'.left_apply h'.exists_left h'.left_side x' (he ▸ hxb) p, he]
  refine
    { injective := fun z z' hzz => ?_
      range_eq := ?_
      labelAt_eq := fun z y hy => ?_
      frame_pos := fun s k hs hsT => ?_
      left_apply := fun v hv =>
        ⟨mem_vertices_union.2 (Or.inl (h.left_apply v hv).1), (h.left_apply v hv).2⟩
      right_apply := fun v hv =>
        ⟨mem_vertices_union.2 (Or.inr (h'.right_apply v hv).1), (h'.right_apply v hv).2⟩
      exists_left := fun p hp hpa => ?_
      exists_right := fun p hp hpd => ?_ }
  · apply Subtype.ext
    rcases hsplit z with ⟨x, hx, hgx⟩ | ⟨x, hx, hgx⟩ <;>
      rcases hsplit z' with ⟨x', hx', hgx'⟩ | ⟨x', hx', hgx'⟩ <;> rw [← hx, ← hx']
    · rw [h.injective (hgx.trans (hzz.trans hgx'.symm))]
    · exact hcommon x x' (hgx.trans (hzz.trans hgx'.symm))
    · exact (hcommon x' x (hgx'.trans (hzz.symm.trans hgx.symm))).symm
    · rw [h'.injective (hgx.trans (hzz.trans hgx'.symm))]
  · refine subset_antisymm (range_subset_iff.2 fun z => ?_) fun y hy => ?_
    · rcases hsplit z with ⟨x, -, hgx⟩ | ⟨x, -, hgx⟩ <;> rw [← hgx]
      · have := h.range_eq.subset (mem_range_self x)
        exact ⟨this.1, this.2.1, this.2.2.trans hbd.le⟩
      · have := h'.range_eq.subset (mem_range_self x)
        exact ⟨this.1, hab.le.trans this.2.1, this.2.2⟩
    · rcases le_total y.2 b with hyb | hyb
      · obtain ⟨x, hx⟩ := h.range_eq.symm.subset
          (show y ∈ M.points ×ˢ Icc a b from ⟨hy.1, hy.2.1, hyb⟩)
        exact ⟨_, (hlx x).trans hx⟩
      · obtain ⟨x, hx⟩ := h'.range_eq.symm.subset
          (show y ∈ M.points ×ˢ Icc b d from ⟨hy.1, hyb, hy.2.2⟩)
        exact ⟨_, (hrx x).trans hx⟩
  · have hsupp : ∀ {R : StratifiedComplex L c} (x : R.Space), x.1 = z.1 →
        R.vertexFinset ⊆ (W.union W').vertexFinset →
        (W.union W').support z.1 = R.support x.1 := fun {R} x hxz hR => by
      ext v
      rw [← ne_zero_iff_mem_support z, ← ne_zero_iff_mem_support x, hxz]
    rcases hsplit z with ⟨x, hx, hgx⟩ | ⟨x, hx, hgx⟩
    · have hsome : (W.label (W.support x.1)).isSome := x.2.2.2.1
      rw [← h.labelAt_eq x y (hgx ▸ hy), labelAt, labelAt, hsupp x hx hlV]
      obtain ⟨l, hl'⟩ := Option.isSome_iff_exists.1 hsome
      change (W.label _).or _ = _
      rw [hl', Option.some_or]
    · rw [← h'.labelAt_eq x y (hgx ▸ hy), labelAt, labelAt, hsupp x hx hrV]
      change (W.label _).or _ = _
      cases hWl : W.label (W'.support x.1) with
      | none => rw [Option.none_or]
      | some l =>
        rw [Option.some_or]
        let x₀ : W.Space := ⟨x.1, mem_points_of_mem_faces (mem_faces.2 (by rw [hWl]; rfl)) x.2.1
          (fun v hv => eq_zero_of_support_subset x subset_rfl hv)
          (sum_eq_one _ x (Finset.filter_subset _ _) subset_rfl)⟩
        have he : evalAt W g x₀ = evalAt W' g x := (hlx x₀).symm.trans (hrx x)
        have hs : W.support x₀.1 = W'.support x.1 := by
          ext v
          rw [← ne_zero_iff_mem_support x₀, ← ne_zero_iff_mem_support x]
        have := h.labelAt_eq x₀ y (by rw [he, hgx]; exact hy)
        rw [labelAt, hs, hWl] at this
        rw [this]
        exact (h'.labelAt_eq x y (hgx ▸ hy)).symm
  · obtain ⟨l, hl', hcard⟩ := hsT
    change (W.label s).or (W'.label s) = some l at hl'
    cases hWl : W.label s with
    | none =>
      rw [hWl, Option.none_or] at hl'
      obtain ⟨u, hu, hgu, hpos⟩ := h'.frame_pos s k hs ⟨l, hl', hcard⟩
      refine ⟨u, hu, hgu, ?_⟩
      change 0 < _ * (((if (W.label s).isSome then W.orient s else W'.orient s : ℤˣ) : ℤ) : ℝ) * _
      simpa [hWl] using hpos
    | some m =>
      rw [hWl, Option.some_or] at hl'
      obtain ⟨u, hu, hgu, hpos⟩ := h.frame_pos s k hs ⟨l, hWl.trans hl', hcard⟩
      refine ⟨u, hu, hgu, ?_⟩
      change 0 < _ * (((if (W.label s).isSome then W.orient s else W'.orient s : ℤˣ) : ℤ) : ℝ) * _
      simpa [hWl] using hpos
  · rcases mem_vertices_union.1 hp with hp | hp
    · exact h.exists_left p hp hpa
    · exact absurd (h'.vertex_snd_mem hp).1 (by linarith)
  · rcases mem_vertices_union.1 hp with hp | hp
    · exact absurd (h.vertex_snd_mem hp).2 (by linarith)
    · exact h'.exists_right p hp hpd

end IsProduct

end DefectTQFT.StratifiedComplex

end

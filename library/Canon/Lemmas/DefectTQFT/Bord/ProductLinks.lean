/-
Links of the end vertices of a product with an interval.
-/
import Canon.Lemmas.DefectTQFT.Bord.LinkEmbedding
import Canon.Lemmas.DefectTQFT.Bord.Product
import Canon.Lemmas.DefectTQFT.Bord.Suspension

/-!
# Ends of products

* `DefectTQFT.StratifiedComplex.IsProduct.link_left`, `IsProduct.link_right`: at the two ends of a
  product of `M` with an interval the link of a vertex is the incoming, resp. outgoing, end cone,
  relative to the link in `M`.
-/

open Finset Topology Filter

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- Where the vertices of an end cone at `v` sit, the apex in the direction of `σ`. -/
def endConePlace (v : ℕ) (σ : ℝ) (q : ℕ) : (ℕ → ℝ) × ℝ :=
  if q = 0 then (0, σ) else (Pi.single (q - 1) 1 - Pi.single v 1, 0)

/-- The linear form that measures the distance from the point over `v` at an end. -/
def endForm (M : StratifiedComplex L c) (v : ℕ) (σ : ℝ) : (ℕ → ℝ) × ℝ →ₗ[ℝ] ℝ :=
  σ • LinearMap.snd ℝ (ℕ → ℝ) ℝ +
    ∑ w ∈ M.vertexFinset.erase v, (LinearMap.proj w).comp (LinearMap.fst ℝ (ℕ → ℝ) ℝ)

theorem endForm_apply (M : StratifiedComplex L c) (v : ℕ) (σ : ℝ) (d : (ℕ → ℝ) × ℝ) :
    endForm M v σ d = σ * d.2 + ∑ w ∈ M.vertexFinset.erase v, d.1 w := by
  simp [endForm]

/-- The sign of moving the element of index `r` of an increasing listing to the end. -/
theorem shuffleSign_erase {k : ℕ} {u : Finset ℕ} (hu : u.card = k + 1) (r : Fin (k + 1)) :
    shuffleSign (u.erase (u.orderEmbOfFin hu r)) {u.orderEmbOfFin hu r} = (-1) ^ (k - r : ℕ) := by
  rw [shuffleSign]
  congr 1
  rw [show k - (r : ℕ) = (Ioi r).card by rw [Fin.card_Ioi]; omega]
  refine (card_bij (fun q _ => (u.orderEmbOfFin hu q, u.orderEmbOfFin hu r)) (fun q hq => ?_)
    (fun q _ q' _ h => (u.orderEmbOfFin hu).injective (Prod.ext_iff.1 h).1) fun q hq => ?_).symm
  · have hlt := (u.orderEmbOfFin hu).lt_iff_lt.2 (mem_Ioi.1 hq)
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_erase.2 ⟨hlt.ne', u.orderEmbOfFin_mem hu q⟩,
      mem_singleton_self _⟩, hlt⟩
  · obtain ⟨hq, hlt⟩ := mem_filter.1 hq
    obtain ⟨hq1, hq2⟩ := mem_product.1 hq
    rw [mem_singleton] at hq2
    obtain ⟨l, hl⟩ : ∃ l, u.orderEmbOfFin hu l = q.1 :=
      Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact mem_of_mem_erase hq1)
    rw [← hl, hq2] at hlt
    exact ⟨l, mem_Ioi.2 ((u.orderEmbOfFin hu).lt_iff_lt.1 hlt), Prod.ext hl hq2.symm⟩

/-- Omitting an element of an increasing listing gives the listing of the rest. -/
theorem orderEmbOfFin_erase {k : ℕ} {u : Finset ℕ} (hu : u.card = k + 1) (r : Fin (k + 1))
    (h₀ : (u.erase (u.orderEmbOfFin hu r)).card = k) (l : Fin k) :
    (u.erase (u.orderEmbOfFin hu r)).orderEmbOfFin h₀ l = u.orderEmbOfFin hu (r.succAbove l) :=
  (congrFun (orderEmbOfFin_unique h₀ (fun l => mem_erase.2
    ⟨fun h => r.succAbove_ne l ((u.orderEmbOfFin hu).injective h),
      u.orderEmbOfFin_mem hu _⟩)
    ((u.orderEmbOfFin hu).strictMono.comp (Fin.strictMono_succAbove r))) l).symm

namespace IsProduct

variable {M : StratifiedComplex L (c + 1)} {W : StratifiedComplex L c} {i o : ℕ → ℕ}
  {g : ℕ → (ℕ → ℝ) × ℝ} {a b : ℝ}

/-- Every vertex sits over a point of `M` within the interval. -/
theorem vertex_mem (h : IsProduct M W i o g a b) {q : ℕ} (hq : q ∈ W.vertices) :
    g q ∈ M.points ×ˢ Set.Icc a b := by
  classical
  let x : W.Space := ⟨Pi.single q 1, mem_points_of_mem_faces (s := {q}) hq
    (fun v => by by_cases hv : v = q <;> simp [hv])
    (fun v hv => by simp [Finset.notMem_singleton.1 hv]) (by simp)⟩
  have hx : evalAt W g x = g q := by
    rw [evalAt_eq_sum W g x (singleton_subset_iff.2 (mem_vertexFinset.2 hq))
      (fun v hv => mem_singleton.2 <| by
        by_contra hne
        exact (mem_filter.1 hv).2 (by simp [x, hne]))]
    simp [x]
  exact hx ▸ h.range_eq.subset ⟨x, rfl⟩

/-- Different vertices sit at different places. -/
theorem vertex_injective (h : IsProduct M W i o g a b) : Set.InjOn g W.vertices :=
  fun p hp q hq hpq => by
    classical
    have hmem : ∀ r ∈ W.vertices, (Pi.single r 1 : ℕ → ℝ) ∈ W.points := fun r hr =>
      mem_points_of_mem_faces (s := {r}) hr (fun v => by by_cases hv : v = r <;> simp [hv])
        (fun v hv => by simp [Finset.notMem_singleton.1 hv]) (by simp)
    have heval : ∀ r (hr : r ∈ W.vertices), evalAt W g ⟨_, hmem r hr⟩ = g r := fun r hr => by
      rw [evalAt, sum_eq_single_of_mem r (mem_vertexFinset.2 hr) fun v _ hv => by simp [hv]]
      simp
    have := congrFun (congrArg Subtype.val
      (h.injective ((heval p hp).trans (hpq.trans (heval q hq).symm)))) p
    by_contra hne
    simp [hne] at this

/-- At an end at height `r` the link of a vertex is the end cone. -/
theorem link_end (h : IsProduct M W i o g a b) (hab : a < b) {e : ℕ → ℕ} {r : ℝ} {σ : ℤˣ}
    (hend : r = a ∧ σ = 1 ∨ r = b ∧ σ = -1)
    (he : ∀ v ∈ M.vertices, e v ∈ W.vertices ∧ g (e v) = (Pi.single v 1, r))
    (hex : ∀ q ∈ W.vertices, (g q).2 = r → ∃ v ∈ M.vertices, e v = q) {v : ℕ}
    (hv : v ∈ M.vertices) :
    EquivalentRel (M.link v).faces (W.link (e v), e) (M.endCone v (-σ), (· + 1)) := by
  classical
  set Q := M.endCone v (-σ)
  set s₀ : ℝ := ((σ : ℤ) : ℝ)
  have hs₀ : s₀ * s₀ = 1 := by
    rcases Int.units_eq_one_or σ with h1 | h1 <;> simp [s₀, h1]
  have hr : r ∈ Set.Icc a b := by
    rcases hend with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [Set.left_mem_Icc.2 hab.le, Set.right_mem_Icc.2 hab.le]
  have hside : ∀ τ ∈ Set.Icc a b, 0 ≤ s₀ * (τ - r) := fun τ hτ => by
    rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [s₀] <;> linarith [hτ.1, hτ.2]
  have hvV : v ∈ M.vertexFinset := mem_vertexFinset.2 hv
  set φ := endForm M v s₀
  obtain ⟨hpV, hgp⟩ := he v hv
  have hfst : ∀ (m : ℕ → ℝ), m ∈ M.points → ∀ τ : ℝ,
      φ ((m, τ) - g (e v)) = s₀ * (τ - r) + (1 - m v) := fun m hm τ => by
    rw [endForm_apply, hgp]
    congr 1
    rw [← hm.2.2.2, ← sum_erase_eq_sub hvV]
    exact sum_congr rfl fun w hw => by simp [Pi.single_eq_of_ne (ne_of_mem_erase hw)]
  have hle : ∀ m ∈ M.points, m v ≤ 1 := fun m hm =>
    hm.2.2.2 ▸ single_le_sum (fun w _ => hm.1 w) hvV
  have hdelta : ∀ m ∈ M.points, m v = 1 → m = Pi.single v 1 := fun m hm h1 => funext fun w => by
    by_cases hw : w = v
    · rw [hw, h1, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hw]
      by_cases hwV : w ∈ M.vertexFinset
      · have := add_le_add_right (single_le_sum (f := m) (fun w _ => hm.1 w)
          (mem_erase.2 ⟨hw, hwV⟩) : m w ≤ ∑ q ∈ M.vertexFinset.erase v, m q) (m v)
        rw [add_sum_erase _ _ hvV, hm.2.2.2, h1] at this
        linarith [hm.1 w]
      · exact hm.2.1 w hwV
  have hφpos : ∀ x : W.Space, evalAt W g x ≠ g (e v) → 0 < φ (evalAt W g x - g (e v)) :=
    fun x hx => by
    obtain ⟨hm, hτ⟩ := h.range_eq.subset ⟨x, rfl⟩
    rw [show evalAt W g x = ((evalAt W g x).1, (evalAt W g x).2) from rfl, hfst _ hm]
    refine lt_of_le_of_ne (add_nonneg (hside _ hτ) (sub_nonneg.2 (hle _ hm))) fun h0 => hx ?_
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hside _ hτ) (sub_nonneg.2 (hle _ hm))).1 h0.symm
    rw [hgp]
    refine Prod.ext (hdelta _ hm (sub_eq_zero.1 h2).symm) (sub_eq_zero.1 ?_)
    rcases mul_eq_zero.1 h1 with h3 | h3
    · simp [h3] at hs₀
    · exact h3
  have hφ : ∀ q ∈ (W.link (e v)).vertices, 0 < φ (g q - g (e v)) := fun q hq => by
    obtain ⟨hpq, -, hins⟩ := mem_faces_link.1 hq
    have hq' : q ∈ W.vertices := mem_vertices_of_mem hins (by simp)
    obtain ⟨hm, hτ⟩ := h.vertex_mem hq'
    rw [show g q = ((g q).1, (g q).2) from rfl, hfst _ hm]
    refine lt_of_le_of_ne (add_nonneg (hside _ hτ) (sub_nonneg.2 (hle _ hm))) fun h0 => hpq ?_
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hside _ hτ) (sub_nonneg.2 (hle _ hm))).1 h0.symm
    have hgq : g q = g (e v) := by
      rw [hgp]
      refine Prod.ext (hdelta _ hm (sub_eq_zero.1 h2).symm) (sub_eq_zero.1 ?_)
      rcases mul_eq_zero.1 h1 with h3 | h3
      · simp [h3] at hs₀
      · exact h3
    exact mem_singleton.2 (h.vertex_injective hq' hpV hgq).symm
  have hQlab : ∀ y : Q.Space, v ∉ ((Q.support y.1).erase 0).image (· - 1) ∧
      Q.labelAt y = M.label (insert v (((Q.support y.1).erase 0).image (· - 1))) := fun y => by
    have hy : (Q.label (Q.support y.1)).isSome := y.2.2.2.1
    change (if _ ∨ v ∈ ((Q.support y.1).erase 0).image (· - 1) then none else _).isSome at hy
    split_ifs at hy with h'
    · simp at hy
    · exact ⟨(not_or.1 h').2, if_neg h'⟩
  have hQv : ∀ y : Q.Space, y.1 (v + 1) = 0 := fun y => by
    by_contra hne
    exact (hQlab y).1 (mem_image.2 ⟨v + 1, mem_erase.2 ⟨by omega,
      (ne_zero_iff_mem_support y _).1 hne⟩, by omega⟩)
  -- the coordinates of the embedded cone
  have heQ : ∀ y : Q.Space, (evalAt Q (endConePlace v s₀) y).2 = s₀ * y.1 0 ∧
      (∀ w, w ≠ v → (evalAt Q (endConePlace v s₀) y).1 w = y.1 (w + 1)) ∧
      (evalAt Q (endConePlace v s₀) y).1 v = y.1 0 - 1 := fun y => by
    refine ⟨?_, fun w hw => ?_, ?_⟩
    · rw [evalAt, Prod.snd_sum, sum_eq_single 0]
      · simp [endConePlace, mul_comm]
      · intro q _ hq; simp [endConePlace, hq]
      · intro h0; simp [y.2.2.1 0 h0]
    · rw [evalAt, Prod.fst_sum, Finset.sum_apply, sum_eq_single (w + 1)]
      · simp [endConePlace, hw]
      · intro q _ hq
        by_cases hq0 : q = 0
        · simp [endConePlace, hq0]
        · have : w ≠ q - 1 := by omega
          simp [endConePlace, hq0, Pi.single_eq_of_ne this, Pi.single_eq_of_ne hw]
      · intro h0; simp [y.2.2.1 _ h0]
    · rw [evalAt, Prod.fst_sum, Finset.sum_apply]
      have : ∀ q ∈ Q.vertexFinset, (y.1 q • endConePlace v s₀ q).1 v =
          (if q = 0 then y.1 q else 0) - y.1 q := fun q _ => by
        by_cases hq0 : q = 0
        · simp [endConePlace, hq0]
        · by_cases hq1 : q - 1 = v
          · obtain rfl : q = v + 1 := by omega
            simp [endConePlace, hQv y]
          · simp [endConePlace, hq0, Pi.single_eq_of_ne (Ne.symm hq1)]
      rw [sum_congr rfl this, sum_sub_distrib, y.2.2.2.2, sum_ite_eq']
      split_ifs with h0
      · rfl
      · rw [y.2.2.1 0 h0]
  have hsumQ : ∀ y : Q.Space, ∑ w ∈ M.vertexFinset.erase v, y.1 (w + 1) = 1 - y.1 0 := fun y => by
    have hU : Q.support y.1 ⊆ insert 0 ((M.vertexFinset.erase v).image (· + 1)) := fun q hq => by
      by_cases hq0 : q = 0
      · simp [hq0]
      · obtain ⟨hvn, hl⟩ := hQlab y
        have hmem : q - 1 ∈ ((Q.support y.1).erase 0).image (· - 1) :=
          mem_image.2 ⟨q, mem_erase.2 ⟨hq0, hq⟩, rfl⟩
        have hface : insert v (((Q.support y.1).erase 0).image (· - 1)) ∈ M.faces := by
          rw [mem_faces, ← hl]
          exact y.2.2.2.1
        exact mem_insert_of_mem (mem_image.2 ⟨q - 1, mem_erase.2 ⟨fun h => hvn (h ▸ hmem),
          subset_vertexFinset hface (mem_insert_of_mem hmem)⟩, by omega⟩)
    have h1 : ∑ q ∈ insert 0 ((M.vertexFinset.erase v).image (· + 1)), y.1 q = 1 := by
      rw [← sum_subset hU fun q _ hq => eq_zero_of_support_subset y subset_rfl hq]
      exact sum_eq_one Q y (filter_subset _ _) subset_rfl
    rw [sum_insert (by simp), sum_image fun p _ q _ h => by simpa using h] at h1
    linarith
  have hφ' : ∀ y, φ (evalAt Q (endConePlace v s₀) y) = 1 := fun y => by
    rw [endForm_apply, (heQ y).1, sum_congr rfl fun w hw => (heQ y).2.1 w (ne_of_mem_erase hw),
      hsumQ, ← mul_assoc, hs₀]
    ring
  have hinjQ : Function.Injective (evalAt Q (endConePlace v s₀)) := fun y y' hy => by
    refine Subtype.ext (funext fun q => ?_)
    rcases eq_or_ne q 0 with rfl | hq0
    · have h1 : s₀ * y.1 0 = s₀ * y'.1 0 := by rw [← (heQ y).1, ← (heQ y').1, hy]
      exact mul_left_cancel₀ (fun h0 => by simp [h0] at hs₀) h1
    · obtain ⟨w, rfl⟩ : ∃ w, q = w + 1 := ⟨q - 1, by omega⟩
      by_cases hw : w = v
      · rw [hw, hQv y, hQv y']
      · rw [← (heQ y).2.1 w hw, ← (heQ y').2.1 w hw, hy]
  -- the points of the star of the vertex and those of the cone
  have hmv : ∀ x : W.Space, 0 < x.1 (e v) → 0 < (evalAt W g x).1 v := fun x hx => by
    rw [fst_evalAt]
    refine sum_pos' (fun q hq => mul_nonneg (x.2.1 q)
      ((h.vertex_mem (mem_vertexFinset.1 hq)).1.1 v)) ⟨e v, mem_vertexFinset.2 hpV, ?_⟩
    simpa [hgp] using hx
  have hfrom : ∀ x : W.Space, 0 < x.1 (e v) → evalAt W g x ≠ g (e v) →
      ∃ (t : ℝ) (y : Q.Space), evalAt W g x = g (e v) + t • evalAt Q (endConePlace v s₀) y := by
    intro x hx hne
    obtain ⟨hm, hτ⟩ := h.range_eq.subset ⟨x, rfl⟩
    set m := (evalAt W g x).1
    set τ := (evalAt W g x).2
    have hT := hφpos x hne
    set T := φ (evalAt W g x - g (e v))
    have hTe : T = s₀ * (τ - r) + (1 - m v) := hfst m hm τ
    let y : ℕ → ℝ := fun q => if q = 0 then s₀ * (τ - r) / T
      else if q - 1 = v then 0 else m (q - 1) / T
    let u := M.support m
    have hvu : v ∈ u := mem_filter.2 ⟨hvV, (hmv x hx).ne'⟩
    let U : Finset ℕ := (insert 0 ((u.erase v).image (· + 1))).filter fun q => y q ≠ 0
    have hy0 : ∀ q, 0 ≤ y q := fun q => by
      simp only [y]
      split_ifs
      · exact div_nonneg (hside _ hτ) hT.le
      · exact le_rfl
      · exact div_nonneg (hm.1 _) hT.le
    have hout : ∀ q ∉ U, y q = 0 := fun q hq => by
      by_contra hyq
      have hq' : q ∉ insert 0 ((u.erase v).image (· + 1)) := fun h => hq (mem_filter.2 ⟨h, hyq⟩)
      obtain ⟨hq0, hqu⟩ := not_or.1 (mt mem_insert.2 hq')
      simp only [y, if_neg hq0] at hyq
      split_ifs at hyq with hqv
      · exact hyq rfl
      · refine hqu (mem_image.2 ⟨q - 1, mem_erase.2 ⟨hqv, mem_filter.2 ⟨?_, ?_⟩⟩, by omega⟩)
        · by_contra hV
          exact hyq (by rw [hm.2.1 _ hV, zero_div])
        · exact fun h0 => hyq (by rw [h0, zero_div])
    have hsum : ∑ q ∈ insert 0 ((u.erase v).image (· + 1)), y q = 1 := by
      rw [sum_insert (by simp), sum_image fun p _ q _ h => by simpa using h,
        show y 0 = s₀ * (τ - r) / T from if_pos rfl,
        sum_congr rfl fun w hw => show y (w + 1) = m w / T by
          simp [y, ne_of_mem_erase hw],
        ← Finset.sum_div, sum_erase_eq_sub hvu,
        show ∑ q ∈ u, m q = 1 from sum_eq_one M ⟨m, hm⟩ (filter_subset _ _) subset_rfl,
        ← add_div, ← hTe, div_self hT.ne']
    have hface : U ∈ Q.faces := by
      have hne' : U.Nonempty := by
        by_contra h0
        rw [← sum_filter_ne_zero] at hsum
        rw [show (insert 0 ((u.erase v).image (· + 1))).filter (fun q => y q ≠ 0) = ∅ from
          not_nonempty_iff_eq_empty.1 h0, sum_empty] at hsum
        exact zero_ne_one hsum
      have hsub : (U.erase 0).image (· - 1) ⊆ u.erase v := fun w hw => by
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hw
        obtain ⟨hq0, hqU⟩ := mem_erase.1 hq
        rcases mem_insert.1 (mem_filter.1 hqU).1 with h0 | h0
        · exact absurd h0 hq0
        · obtain ⟨w', hw', rfl⟩ := mem_image.1 h0
          simpa using hw'
      rw [mem_faces]
      change (if U = ∅ ∨ v ∈ (U.erase 0).image (· - 1) then none else _).isSome
      rw [if_neg (not_or.2 ⟨hne'.ne_empty, fun hv' => (mem_erase.1 (hsub hv')).1 rfl⟩)]
      exact M.isSome_of_subset hm.2.2.1
        (insert_subset hvu (hsub.trans (erase_subset _ _))) (insert_nonempty _ _)
    refine ⟨T, ⟨y, mem_points_of_mem_faces hface hy0 hout
      ((sum_filter_ne_zero _).trans hsum)⟩, ?_⟩
    obtain ⟨h2, hw, hvv⟩ := heQ ⟨y, mem_points_of_mem_faces hface hy0 hout
      ((sum_filter_ne_zero _).trans hsum)⟩
    rw [hgp]
    refine Prod.ext (funext fun w => ?_) ?_
    · by_cases hwv : w = v
      · subst hwv
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, hvv, y, if_pos]
        field_simp
        linarith [hTe]
      · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
          Pi.single_eq_of_ne hwv, smul_eq_mul, hw w hwv, zero_add, y, Nat.add_sub_cancel,
          if_neg hwv, Nat.succ_ne_zero, if_false]
        change m w = _
        field_simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h2, y, if_pos]
      change τ = _
      field_simp
      linear_combination -(τ - r) * hs₀
  have hto : ∀ y : Q.Space, ∃ t : ℝ, 0 < t ∧ ∃ x : W.Space,
      0 < x.1 (e v) ∧ evalAt W g x = g (e v) + t • evalAt Q (endConePlace v s₀) y := by
    intro y
    obtain ⟨h2, hw, hvv⟩ := heQ y
    -- close to the vertex the coordinate at it is positive
    have hclosed : IsClosed (evalAt W g '' {x | x.1 (e v) = 0}) := by
      refine (IsCompact.image ?_ (continuous_finsetSum _ fun q _ =>
        ((continuous_apply q).comp continuous_subtype_val).smul continuous_const)).isClosed
      exact (isClosed_eq ((continuous_apply _).comp continuous_subtype_val)
        continuous_const).isCompact
    have hnot : g (e v) ∉ evalAt W g '' {x | x.1 (e v) = 0} := by
      rintro ⟨x, hx, hgx⟩
      have hmem : (Pi.single (e v) 1 : ℕ → ℝ) ∈ W.points :=
        mem_points_of_mem_faces (s := {e v}) hpV (fun q => by by_cases hq : q = e v <;> simp [hq])
          (fun q hq => by simp [Finset.notMem_singleton.1 hq]) (by simp)
      have : evalAt W g ⟨_, hmem⟩ = g (e v) := by
        rw [evalAt, sum_eq_single_of_mem _ (mem_vertexFinset.2 hpV) fun q _ hq => by simp [hq]]
        simp
      have h1 := h.injective (hgx.trans this.symm)
      simp only [Set.mem_ofPred_eq, h1, Pi.single_eq_same] at hx
      exact one_ne_zero hx
    have hev : ∀ᶠ t : ℝ in 𝓝 0, g (e v) + t • evalAt Q (endConePlace v s₀) y ∉
        evalAt W g '' {x | x.1 (e v) = 0} := by
      have hc : Continuous fun t : ℝ => g (e v) + t • evalAt Q (endConePlace v s₀) y :=
        continuous_const.add (continuous_id.smul continuous_const)
      refine hc.continuousAt.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds ?_)
      simpa using hnot
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    let t := min (ε / 2) (min 1 (b - a))
    have ht : 0 < t := lt_min (by linarith) (lt_min one_pos (sub_pos.2 hab))
    have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have htb : t ≤ b - a := (min_le_right _ _).trans (min_le_right _ _)
    have hy1 : y.1 0 ≤ 1 := by
      have := hsumQ y
      linarith [sum_nonneg fun w (_ : w ∈ M.vertexFinset.erase v) => y.2.1 (w + 1)]
    set U := Q.support y.1
    obtain ⟨hvU, hlU⟩ := hQlab y
    have hface : insert v ((U.erase 0).image (· - 1)) ∈ M.faces := by
      rw [mem_faces, ← hlU]
      exact y.2.2.2.1
    have hmem : g (e v) + t • evalAt Q (endConePlace v s₀) y ∈ M.points ×ˢ Set.Icc a b := by
      rw [hgp]
      refine ⟨mem_points_of_mem_faces hface (fun w => ?_) (fun w hwU => ?_) ?_, ?_⟩
      · by_cases hwv : w = v
        · subst hwv
          simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
            smul_eq_mul, hvv]
          nlinarith [y.2.1 0]
        · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
            Pi.single_eq_of_ne hwv, smul_eq_mul, hw w hwv, zero_add]
          exact mul_nonneg ht.le (y.2.1 _)
      · obtain ⟨hwv, hwi⟩ := not_or.1 (mt mem_insert.2 hwU)
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
          Pi.single_eq_of_ne hwv, smul_eq_mul, hw w hwv, zero_add]
        rw [eq_zero_of_support_subset y subset_rfl fun hm => hwi
          (mem_image.2 ⟨w + 1, mem_erase.2 ⟨by omega, hm⟩, by omega⟩), mul_zero]
      · rw [sum_subset (subset_vertexFinset hface) fun w _ hwU => ?_, ← add_sum_erase _ _ hvV]
        · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
            smul_eq_mul, hvv]
          rw [sum_congr rfl fun w hw' => show (Pi.single v (1 : ℝ) : ℕ → ℝ) w +
              t * (evalAt Q (endConePlace v s₀) y).1 w = t * y.1 (w + 1) by
            rw [Pi.single_eq_of_ne (ne_of_mem_erase hw'), hw w (ne_of_mem_erase hw'), zero_add],
            ← mul_sum, hsumQ]
          ring
        · obtain ⟨hwv, hwi⟩ := not_or.1 (mt mem_insert.2 hwU)
          simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
            Pi.single_eq_of_ne hwv, smul_eq_mul, hw w hwv, zero_add]
          rw [eq_zero_of_support_subset y subset_rfl fun hm => hwi
            (mem_image.2 ⟨w + 1, mem_erase.2 ⟨by omega, hm⟩, by omega⟩), mul_zero]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h2]
        have := mul_le_mul htb hy1 (y.2.1 0) (sub_pos.2 hab).le
        rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [s₀] <;> constructor <;>
          nlinarith [y.2.1 0]
    obtain ⟨x, hx⟩ := h.range_eq.symm.subset hmem
    refine ⟨t, ht, x, (x.2.1 _).lt_of_ne' fun h0 => hball ?_ ⟨x, h0, hx⟩, hx⟩
    rw [Real.dist_0_eq_abs, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hlab : ∀ (x : W.Space) (y : Q.Space) (t : ℝ), 0 < t → 0 < x.1 (e v) →
      evalAt W g x = g (e v) + t • evalAt Q (endConePlace v s₀) y →
      Q.labelAt y = W.labelAt x := by
    intro x y t ht hxp hx
    obtain ⟨hm, -⟩ := h.range_eq.subset ⟨x, rfl⟩
    obtain ⟨-, hw, -⟩ := heQ y
    rw [(hQlab y).2, h.labelAt_eq x ⟨_, hm⟩ rfl, labelAt]
    congr 1
    ext w
    rw [← ne_zero_iff_mem_support (⟨_, hm⟩ : M.Space), mem_insert, mem_image]
    change _ ↔ (evalAt W g x).1 w ≠ 0
    by_cases hwv : w = v
    · exact iff_of_true (Or.inl hwv) (hwv ▸ (hmv x hxp).ne')
    · rw [hx, hgp]
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hwv,
        smul_eq_mul, hw w hwv, zero_add, mul_ne_zero_iff, ne_eq, ht.ne', not_false_eq_true,
        true_and, hwv, false_or]
      refine ⟨?_, fun hy => ⟨w + 1, mem_erase.2 ⟨by omega, (ne_zero_iff_mem_support y _).1 hy⟩,
        by omega⟩⟩
      rintro ⟨q, hq, rfl⟩
      obtain ⟨hq0, hqU⟩ := mem_erase.1 hq
      rw [show q - 1 + 1 = q by omega]
      exact (ne_zero_iff_mem_support y q).2 hqU
  have horient : ∀ (l t : Finset ℕ) (k : ℕ) (hl : l.card = k) (ht : t.card = k)
      (A : Matrix (Fin k) (Fin k) ℝ), (W.link (e v)).IsTop l → Q.IsTop t → A.det ≠ 0 →
      (∀ j, ∑ j', A j j' = 1) →
      (∀ j, endConePlace v s₀ (t.orderEmbOfFin ht j) =
        ∑ j', A j j' • radialPlace g (e v) φ (l.orderEmbOfFin hl j')) →
      0 < (((W.link (e v)).orient l : ℤ) : ℝ) * ((Q.orient t : ℤ) : ℝ) * A.det := by
    intro l t k hl ht A hlT htT _ _ hrow
    obtain ⟨hpl, hlne, hins⟩ := mem_faces_link.1 hlT.mem_faces
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
      Nat.exists_eq_add_of_le' (hl ▸ card_pos.2 hlne)
    have hsT : W.IsTop (insert (e v) l) := (isTop_link hlT.mem_faces).1 hlT
    set s := insert (e v) l
    have hs : s.card = m + 1 + 1 := by rw [card_insert_of_notMem hpl, hl]
    obtain ⟨u, hu, hgu, hpos⟩ := h.frame_pos s (m + 1) hs hsT
    have hvu : v ∈ u := by
      by_contra hvu
      have := hgu (e v) (mem_insert_self _ _) v hvu
      simp [hgp] at this
    obtain ⟨ρ, hρ⟩ : ∃ ρ, s.orderEmbOfFin hs ρ = e v :=
      Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact mem_insert_self _ _)
    have hsl : s.erase (s.orderEmbOfFin hs ρ) = l := by rw [hρ]; exact erase_insert hpl
    have hls : ∀ j, l.orderEmbOfFin hl j = s.orderEmbOfFin hs (ρ.succAbove j) := fun j => by
      rw [← orderEmbOfFin_erase hs ρ (by rw [hsl]; exact hl) j]
      simp only [hsl]
    have hQT : Q.IsTop t := htT
    obtain ⟨x, hx, hxc⟩ := htT
    have hx' : (if t = ∅ ∨ v ∈ (t.erase 0).image (· - 1) then none
        else M.label (insert v ((t.erase 0).image (· - 1)))) = some x := hx
    split_ifs at hx' with hcond
    obtain ⟨-, hvt⟩ := not_or.1 hcond
    have h0t : 0 ∈ t := (isConeAt_endCone M hv (-σ)).mem_of_isTop hQT
    set t' := (t.erase 0).image (· - 1)
    have hinj1 : Set.InjOn (fun q => q - 1) (t.erase 0 : Set ℕ) := fun p hp q hq hpq => by
      have := ne_of_mem_erase (mem_coe.1 hp)
      have := ne_of_mem_erase (mem_coe.1 hq)
      simp only at hpq
      omega
    have ht' : t'.card = m := by
      rw [card_image_of_injOn hinj1, card_erase_of_mem h0t, ht, Nat.add_sub_cancel]
    have hface : insert v t' ∈ M.faces := mem_faces.2 (by rw [hx']; rfl)
    have hts : ∀ q ∈ t', q + 1 ∈ t := fun q hq => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      have := ne_of_mem_erase hp
      rw [show p - 1 + 1 = p by omega]
      exact mem_of_mem_erase hp
    have ht'u : t' ⊆ u := fun w hw => by
      by_contra hwu
      have hwv : w ≠ v := fun h => hvt (h ▸ hw)
      obtain ⟨j, hj⟩ : ∃ j, t.orderEmbOfFin ht j = w + 1 :=
        Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hts w hw)
      have := congrFun (congrArg Prod.fst (hrow j)) w
      rw [hj, Prod.fst_sum, Finset.sum_apply, sum_eq_zero fun j' _ => ?_] at this
      · simp [endConePlace, hwv] at this
      · have hg0 := hgu _ (hls j' ▸ s.orderEmbOfFin_mem hs _ :
          l.orderEmbOfFin hl j' ∈ s) w hwu
        simp [radialPlace, hgp, hg0, Pi.single_eq_of_ne hwv]
    have huins : insert v t' = u := eq_of_subset_of_card_le (insert_subset hvu ht'u)
      (by rw [card_insert_of_notMem hvt, ht', hu])
    obtain ⟨γ, hγ⟩ : ∃ γ, u.orderEmbOfFin hu γ = v :=
      Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hvu)
    have hut : u.erase (u.orderEmbOfFin hu γ) = t' := by
      rw [hγ, ← huins, erase_insert hvt]
    have htu : ∀ j, t'.orderEmbOfFin ht' j = u.orderEmbOfFin hu (γ.succAbove j) := fun j => by
      rw [← orderEmbOfFin_erase hu γ (by rw [hut]; exact ht') j]
      simp only [hut]
    have hsu : ∀ q ∈ s, ∑ j, (g q).1 (u.orderEmbOfFin hu j) = 1 := fun q hq => by
      have hqW : q ∈ W.vertices := mem_vertices_of_mem hins hq
      rw [← (h.vertex_mem hqW).1.2.2.2,
        ← sum_subset (huins ▸ subset_vertexFinset hface : u ⊆ M.vertexFinset)
          fun w _ hw => hgu q hq w hw]
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ u hu, Finset.sum_map]
      rfl
    -- the three matrices
    let T' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun j j' =>
      (Fin.snoc (fun q => (endConePlace v s₀ (t.orderEmbOfFin ht j)).1 (t'.orderEmbOfFin ht' q))
        (endConePlace v s₀ (t.orderEmbOfFin ht j)).2 : Fin (m + 1) → ℝ) j'
    let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun j j' =>
      (Fin.snoc (fun q => (g (l.orderEmbOfFin hl j)).1 (t'.orderEmbOfFin ht' q))
        ((g (l.orderEmbOfFin hl j)).2 - r) : Fin (m + 1) → ℝ) j'
    let φs : Fin (m + 1) → ℝ := fun j => (φ (g (l.orderEmbOfFin hl j) - g (e v)))⁻¹
    have hφs : ∀ j, 0 < φs j := fun j => inv_pos.2 (hφ _ (mem_vertexFinset.1
      (subset_vertexFinset hlT.mem_faces (l.orderEmbOfFin_mem hl j))))
    have hmul : T' = A * Matrix.of fun j j' => φs j * D j j' := by
      ext j j'
      have hj := hrow j
      refine Fin.lastCases ?_ (fun q => ?_) j'
      · have := congrArg Prod.snd hj
        simp only [T', D, Matrix.mul_apply, Matrix.of_apply, Fin.snoc_last]
        rw [this, Prod.snd_sum]
        refine sum_congr rfl fun j'' _ => ?_
        simp [radialPlace, hgp, φs]
      · have := congrFun (congrArg Prod.fst hj) (t'.orderEmbOfFin ht' q)
        have hne : t'.orderEmbOfFin ht' q ≠ v := fun h =>
          hvt (h ▸ t'.orderEmbOfFin_mem ht' q)
        simp only [T', D, Matrix.mul_apply, Matrix.of_apply, Fin.snoc_castSucc]
        rw [this, Prod.fst_sum, Finset.sum_apply]
        refine sum_congr rfl fun j'' _ => ?_
        simp [radialPlace, hgp, φs, Pi.single_eq_of_ne hne]
    have htord : ∀ j, t.orderEmbOfFin ht j =
        (Fin.cons 0 (fun q => t'.orderEmbOfFin ht' q + 1) : Fin (m + 1) → ℕ) j := fun j => by
      refine (congrFun (orderEmbOfFin_unique ht (fun j => ?_) ?_) j).symm
      · refine Fin.cases ?_ (fun q => ?_) j
        · simpa using h0t
        · simpa using hts _ (t'.orderEmbOfFin_mem ht' q)
      · intro j j' hjj
        refine Fin.cases (fun hjj => ?_) (fun q hjj => ?_) j hjj
        · obtain ⟨q', rfl⟩ := Fin.exists_succ_eq.2 hjj.ne'
          simp
        · obtain ⟨q', rfl⟩ := Fin.exists_succ_eq.2
            ((Fin.succ_pos q).trans hjj).ne'
          simpa using (t'.orderEmbOfFin ht').strictMono (Fin.succ_lt_succ_iff.1 hjj)
    have hT' : T'.det = (-1) ^ m * s₀ := by
      rw [Matrix.det_succ_row _ 0, sum_eq_single (Fin.last m)]
      · rw [show T' 0 (Fin.last m) = s₀ by simp [T', htord 0, endConePlace],
          show T'.submatrix (Fin.succAbove 0) (Fin.last m).succAbove = 1 from ?_, Matrix.det_one]
        · simp
        · ext q q'
          have hne : t'.orderEmbOfFin ht' q' ≠ v := fun h =>
            hvt (h ▸ t'.orderEmbOfFin_mem ht' q')
          simp [T', htord, endConePlace, Matrix.one_apply, Pi.single_apply, Ne.symm hne, eq_comm]
      · intro j' _ hj'
        obtain ⟨q, rfl⟩ := Fin.exists_castSucc_eq.2 hj'
        simp [T', htord 0, endConePlace]
      · simp
    have hS : (productFrame g s hs u hu).det =
        -(((shuffleSign l {e v} : ℤ) : ℝ) * ((shuffleSign t' {v} : ℤ) : ℝ) * D.det) := by
      let S := productFrame g s hs u hu
      let c' : Fin (m + 1 + 1) → ℝ := Fin.snoc (fun _ => -r) 1
      have h1 := Matrix.det_updateCol_sum S (Fin.last (m + 1)) c'
      rw [show c' (Fin.last (m + 1)) = 1 from Fin.snoc_last _ _, one_smul] at h1
      rw [← h1]
      set S' := S.updateCol (Fin.last (m + 1)) fun j => ∑ j', c' j' • S j j'
      have hlast : ∀ j, S' j (Fin.last (m + 1)) = (g (s.orderEmbOfFin hs j)).2 - r := fun j => by
        simp only [S', Matrix.updateCol_self]
        rw [Fin.sum_univ_castSucc]
        simp only [c', Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul, one_mul, S, productFrame,
          Matrix.of_apply]
        rw [← mul_sum, hsu _ (s.orderEmbOfFin_mem hs j)]
        ring
      have hcol : ∀ j q, S' j (Fin.castSucc q) =
          (g (s.orderEmbOfFin hs j)).1 (u.orderEmbOfFin hu q) := fun j q => by
        simp [S', S, productFrame, (Fin.castSucc_lt_last q).ne]
      rw [Matrix.det_succ_row _ ρ, sum_eq_single γ.castSucc]
      · rw [hcol, hρ, hγ, hgp, show S'.submatrix ρ.succAbove γ.castSucc.succAbove = D from ?_]
        · have hsh1 : shuffleSign l {e v} = (-1) ^ (m + 1 - ρ : ℕ) := by
            have := shuffleSign_erase hs ρ
            rwa [hsl, hρ] at this
          have hsh2 : shuffleSign t' {v} = (-1) ^ (m - γ : ℕ) := by
            have := shuffleSign_erase hu γ
            rwa [hut, hγ] at this
          rw [hsh1, hsh2]
          push_cast
          simp only [Pi.single_eq_same, mul_one]
          have hρle : (ρ : ℕ) ≤ m + 1 := Nat.lt_succ_iff.1 ρ.isLt
          have hγle : (γ : ℕ) ≤ m := Nat.lt_succ_iff.1 γ.isLt
          have hpow : (-1 : ℝ) ^ ((m + 1 - ρ) + (m - γ) + ((ρ : ℕ) + γ)) = -1 := by
            rw [show (m + 1 - (ρ : ℕ)) + (m - γ) + ((ρ : ℕ) + γ) = 2 * m + 1 by omega, pow_succ,
              pow_mul]
            simp
          have hsq : (-1 : ℝ) ^ ((ρ : ℕ) + γ) * (-1) ^ ((ρ : ℕ) + γ) = 1 := by
            rw [← mul_pow]; simp
          rw [pow_add, pow_add (-1 : ℝ) (m + 1 - ρ)] at hpow
          rw [Fin.val_castSucc]
          linear_combination D.det * (-1 : ℝ) ^ ((ρ : ℕ) + γ) * hpow +
            (-(D.det * ((-1 : ℝ) ^ (m + 1 - (ρ : ℕ)) * (-1) ^ (m - (γ : ℕ))))) * hsq
        · ext j j'
          refine Fin.lastCases ?_ (fun q => ?_) j'
          · simp [D, hlast, hls, Fin.succAbove_ne_last_last (Fin.castSucc_lt_last γ).ne]
          · simp [D, hls, htu, Fin.castSucc_succAbove_castSucc, hcol]
      · intro j _ hj
        refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
        rcases Fin.eq_castSucc_or_eq_last j with ⟨q, rfl⟩ | rfl
        · rw [hcol, hρ, hgp]
          exact Pi.single_eq_of_ne (fun h => hj (congrArg Fin.castSucc
            ((u.orderEmbOfFin hu).injective (h.trans hγ.symm)))) _
        · rw [hlast, hρ, hgp, sub_self]
      · simp
    have hdetA : T'.det = A.det * ((∏ j, φs j) * D.det) := by
      rw [hmul, Matrix.det_mul, Matrix.det_mul_column]
    have hQo : Q.orient t = -σ * M.orient u * shuffleSign t' {v} * (-1) ^ m := by
      simp only [Q, endCone, topOrient]
      rw [if_pos ⟨x, hx, hxc⟩, huins, card_erase_of_mem h0t, ht, Nat.add_sub_cancel]
    have hprod : 0 < ∏ j, φs j := prod_pos fun j _ => hφs j
    rw [hS] at hpos
    rw [hT'] at hdetA
    rw [orient_link hlT, hQo]
    push_cast
    have hm2 : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    have hD : D.det ≠ 0 := fun h0 => by simp [h0] at hpos
    have hA' : A.det = (-1) ^ m * s₀ / ((∏ j, φs j) * D.det) := by
      rw [eq_div_iff (mul_ne_zero hprod.ne' hD)]
      exact hdetA.symm
    set X := ((W.orient s : ℤ) : ℝ) * ((shuffleSign l {e v} : ℤ) : ℝ) *
      (((M.orient u : ℤ) : ℝ) * ((shuffleSign t' {v} : ℤ) : ℝ))
    refine lt_of_lt_of_eq (b := -X / ((∏ j, φs j) * D.det)) ?_ ?_
    · rw [← mul_div_mul_right _ _ hD, mul_assoc (∏ j, φs j)]
      exact div_pos (lt_of_lt_of_eq hpos (by ring)) (mul_pos hprod (mul_self_pos.2 hD))
    · rw [hA', show (((σ : ℤ) : ℝ)) = s₀ from rfl]
      calc -X / ((∏ j, φs j) * D.det)
          = -X / ((∏ j, φs j) * D.det) * ((s₀ * s₀) * ((-1) ^ m * (-1) ^ m)) := by
            rw [hs₀, hm2, mul_one, mul_one]
        _ = _ := by ring
  obtain ⟨E, hE⟩ := exists_iso_link (Q := Q) h.injective hinjQ hφ hφ' hfrom hto hlab horient
  refine ⟨E, fun s hs w h0 h1 => ?_⟩
  obtain ⟨hvs, hsne, hins⟩ := mem_faces_link.1 hs
  -- the same simplex in the end, in the link and in the cone
  have hinjE : Set.InjOn e (insert v s : Finset ℕ) := fun p hp q hq hpq => by
    have hp' := mem_vertices_of_mem hins (mem_coe.1 hp)
    have hq' := mem_vertices_of_mem hins (mem_coe.1 hq)
    have := congrFun (congrArg Prod.fst ((he p hp').2.symm.trans (hpq ▸ (he q hq').2))) p
    by_contra hne
    simp [hne] at this
  have hWface : (insert v s).image e ∈ W.faces := by
    have hN : 0 < ((insert v s).card : ℝ) := by
      exact_mod_cast card_pos.2 (insert_nonempty v s)
    have hside' : (∀ q ∈ W.vertices, r ≤ (g q).2) ∨ ∀ q ∈ W.vertices, (g q).2 ≤ r := by
      rcases hend with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [h.left_side, h.right_side]
    obtain ⟨x, hx, -⟩ := h.exists_end hr he hex hside' hins
      (fun _ => ((insert v s).card : ℝ)⁻¹) (fun _ => (inv_pos.2 hN).le)
      (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN.ne'])
    have : W.support x.1 = (insert v s).image e := by
      ext q
      rw [← ne_zero_iff_mem_support, hx, markPoint, mem_image]
      refine ⟨fun hne => ?_, fun ⟨p, hp, hpq⟩ => ne_of_gt
        (sum_pos (fun _ _ => inv_pos.2 hN) ⟨p, mem_filter.2 ⟨hp, hpq⟩⟩)⟩
      obtain ⟨p, hp, -⟩ := exists_ne_zero_of_sum_ne_zero hne
      exact ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
    exact this ▸ x.2.2.2.1
  have hlink : s.image e ∈ (W.link (e v)).faces := by
    refine mem_faces_link.2 ⟨fun h' => ?_, hsne.image _, by rwa [← image_insert]⟩
    obtain ⟨p, hp, hpe⟩ := mem_image.1 h'
    exact hvs (hinjE (by simp [hp]) (by simp) hpe ▸ hp)
  have hcone : s.image (· + 1) ∈ Q.faces := by
    rw [mem_faces]
    change (if s.image (· + 1) = ∅ ∨ v ∈ ((s.image (· + 1)).erase 0).image (· - 1) then none
      else M.label (insert v (((s.image (· + 1)).erase 0).image (· - 1)))).isSome
    rw [erase_eq_of_notMem (by simp), image_image,
      (image_congr fun p _ => Nat.add_sub_cancel p 1 : s.image ((· - 1) ∘ (· + 1)) = s.image id),
      image_id, if_neg (not_or.2 ⟨(hsne.image _).ne_empty, hvs⟩)]
    exact hins
  have hmark : ∀ f : ℕ → ℕ, Set.InjOn f s → (∀ q, 0 ≤ markPoint f s w q) ∧
      (∀ q ∉ s.image f, markPoint f s w q = 0) ∧ ∑ q ∈ s.image f, markPoint f s w q = 1 :=
    fun f hf => ⟨fun q => sum_nonneg fun p _ => h0 p,
      fun q hq => sum_eq_zero fun p hp =>
        (hq (mem_image.2 ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩)).elim,
      by rw [← h1]; exact (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem f hp) w)⟩
  have hinjs : Set.InjOn e s := hinjE.mono (coe_subset.2 (subset_insert _ _))
  obtain ⟨a1, a2, a3⟩ := hmark e hinjs
  obtain ⟨b1, b2, b3⟩ := hmark (· + 1) fun p _ q _ hpq => by simpa using hpq
  refine ⟨⟨_, mem_points_of_mem_faces hlink a1 a2 a3⟩, rfl, ?_⟩
  rw [hE _ ⟨_, mem_points_of_mem_faces hcone b1 b2 b3⟩ ?_]
  have hval : ∀ {f : ℕ → ℕ}, Set.InjOn f s → ∀ p ∈ s, markPoint f s w (f p) = w p :=
    fun {f} hf p hp => by
    rw [markPoint, sum_filter, sum_eq_single_of_mem p hp fun q hq hqp =>
      if_neg fun h' => hqp (hf hq hp h'), if_pos rfl]
  rw [evalAt_eq_sum _ _ _ (subset_vertexFinset hlink) (fun q hq => by_contra fun hc =>
      (mem_filter.1 hq).2 (a2 q hc)),
    evalAt_eq_sum _ _ _ (subset_vertexFinset hcone) (fun q hq => by_contra fun hc =>
      (mem_filter.1 hq).2 (b2 q hc)),
    sum_image hinjs, sum_image fun p _ q _ hpq => by simpa using hpq]
  refine sum_congr rfl fun p hp => ?_
  change markPoint e s w (e p) • _ = markPoint (· + 1) s w (p + 1) • _
  rw [hval hinjs p hp, hval (fun p _ q _ hpq => by simpa using hpq) p hp]
  congr 1
  have hpV' : p ∈ M.vertices := mem_vertices_of_mem hins (mem_insert_of_mem hp)
  have hpv : p ≠ v := fun h' => hvs (h' ▸ hp)
  have hφp : φ (g (e p) - g (e v)) = 1 := by
    rw [(he p hpV').2]
    rw [hfst _ (mem_points_of_mem_faces (s := {p}) hpV'
      (fun q => by by_cases hq : q = p <;> simp [hq])
      (fun q hq => by simp [Finset.notMem_singleton.1 hq]) (by simp)), sub_self, mul_zero, zero_add,
      Pi.single_eq_of_ne hpv.symm, sub_zero]
  rw [radialPlace, hφp, inv_one, one_smul, (he p hpV').2, hgp]
  simp [endConePlace]

/-- At the lower end the link of a vertex is the incoming end cone. -/
theorem link_left (h : IsProduct M W i o g a b) (hab : a < b) {v : ℕ} (hv : v ∈ M.vertices) :
    EquivalentRel (M.link v).faces (W.link (i v), i) (M.endCone v (-1), (· + 1)) :=
  h.link_end hab (Or.inl ⟨rfl, rfl⟩) h.left_apply h.exists_left hv

/-- At the upper end the link of a vertex is the outgoing end cone. -/
theorem link_right (h : IsProduct M W i o g a b) (hab : a < b) {v : ℕ} (hv : v ∈ M.vertices) :
    EquivalentRel (M.link v).faces (W.link (o v), o) (M.endCone v 1, (· + 1)) := by
  simpa using h.link_end hab (Or.inr ⟨rfl, rfl⟩) h.right_apply h.exists_right hv

end IsProduct

end DefectTQFT.StratifiedComplex

end

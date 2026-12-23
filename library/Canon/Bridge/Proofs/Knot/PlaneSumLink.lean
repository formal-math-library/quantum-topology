/-
The normal form of a plane sum of links.
-/
import Canon.Bridge.Proofs.Knot.PlaneSumLegs
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage

/-!
# Plane sums of links in normal form

A plane sum of links meets the plane in one component. This component and the components of the
summands that close its two halves make a plane sum of knots. The other components lie on one
side each and are shared with the summand of that side. So the knots are brought to round legs by
isotopies that carry the other components along.

## Main results

* `Canon.Link.exists_normalForm_of_isPlaneSum`
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Filter Function

namespace Canon

/-- A link with every component run through another parameter. -/
def Link.reparamComponents (L : Link) (h : Fin L.numComponents → CircleReparam) : Link where
  numComponents := L.numComponents
  curve i t := L.curve i ((h i).toFun t)
  smooth i := (L.smooth i).comp (h i).smooth
  periodic i t := by simp only [(h i).map_add_one]; exact L.periodic i _
  deriv_ne_zero i t := ((L.componentKnot i).reparam (h i)).deriv_curve_ne_zero t
  eq_imp i j s t e := by
    obtain ⟨rfl, k, hk⟩ := L.eq_imp i j _ _ e
    rw [← (h i).map_add_int] at hk
    exact ⟨rfl, k, (h i).strictMono.injective hk⟩

/-- A change of the parameters keeps the isotopy class. -/
theorem Link.isIsotopic_reparamComponents (L : Link) (h : Fin L.numComponents → CircleReparam) :
    L.IsIsotopic (L.reparamComponents h) :=
  ⟨Equiv.refl _, .refl, fun i => (h i).symm, fun i t => by
    change L.curve i t = L.curve i ((h i).toFun ((h i).symm.toFun t))
    rw [show (h i).toFun ((h i).symm.toFun t) = t from (h i).toFun_symm t]⟩

/-- A normal form depends only on the three curves. -/
theorem Tie.IsNormalForm.congr_curve {A B L A' B' L' : Knot} {δ : ℝ}
    (h : Tie.IsNormalForm A B L δ) (hA : A'.curve = A.curve) (hB : B'.curve = B.curve)
    (hL : L'.curve = L.curve) : Tie.IsNormalForm A' B' L' δ :=
  ⟨h.pos, h.le_eighth, hA ▸ h.left_circle, hA ▸ h.left_neg, hB ▸ h.right_circle,
    hB ▸ h.right_pos, hL ▸ hB ▸ h.eq_right, hL ▸ hA ▸ h.eq_left⟩

/-- A closed curve contained in another covers it. -/
theorem Knot.range_curve_eq_of_subset {K K' : Knot} (h : range K.curve ⊆ range K'.curve) :
    range K.curve = range K'.curve := by
  refine h.antisymm ?_
  have per : ∀ (J : Knot) s t, J.curve s = J.curve t → ∃ k : ℤ, t = s + k := fun J s t e =>
    (J.1.eq_imp _ _ s t e).2
  obtain ⟨r, g, hg⟩ := exists_circleReparam K.contDiff_curve K'.contDiff_curve K.periodic_curve
    K'.periodic_curve K.deriv_curve_ne_zero K'.deriv_curve_ne_zero (per K) (per K') h
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, rfl⟩ := g.surjective t
  exact ⟨_, hg s⟩

/-- Two components of two links with a common stretch cover the same points. -/
theorem Link.range_curve_eq_of_mem {M₁ M : Link} {k : Fin M₁.numComponents}
    {j : Fin M.numComponents} {q : EuclideanSpace ℝ (Fin 3)} (hsub : range (M.curve j) ⊆ M₁.image)
    (hk : q ∈ range (M₁.curve k)) (hj : q ∈ range (M.curve j)) :
    range (M₁.curve k) = range (M.curve j) := by
  obtain ⟨k', hk'⟩ := M₁.exists_subset_range (isPreconnected_range (M.smooth j).continuous)
    (range_nonempty _) hsub
  obtain ⟨s, hs⟩ := hk
  obtain ⟨t, ht⟩ := hk' hj
  obtain ⟨rfl, -⟩ := M₁.eq_imp k' k t s (ht.trans hs.symm)
  exact (Knot.range_curve_eq_of_subset (K := M.componentKnot j) (K' := M₁.componentKnot k')
    (by simpa only [componentKnot_curve] using hk')).symm

/-- A closed curve does not cross the plane `x = 0` exactly once in a period. -/
theorem Knot.exists_second_zero (K : Knot) {a : ℝ} (h0 : K.curve a 0 = 0)
    (hd : deriv (fun u => K.curve u 0) a ≠ 0) : ∃ t ∈ Ioo a (a + 1), K.curve t 0 = 0 := by
  set f : ℝ → ℝ := fun u => K.curve u 0 with hf
  have hdf : Differentiable ℝ f := (K.contDiff_curve_apply 0).differentiable (by simp)
  have hper : ∀ t, f (t + 1) = f t := fun t => by simp only [hf, K.periodic_curve t]
  by_contra! hne
  have key : ∀ u ∈ Ioo a (a + 1), ∀ v ∈ Ioo a (a + 1), ¬(f u < 0 ∧ 0 < f v) := by
    rintro u hu v hv ⟨hu0, hv0⟩
    obtain ⟨w, hw, hw0⟩ := isPreconnected_Ioo.intermediate_value hu hv
      hdf.continuous.continuousOn ⟨hu0.le, hv0.le⟩
    exact hne w hw hw0
  have hR := Ioo_mem_nhdsGT (show a < a + 1 by linarith)
  have hL := Ioo_mem_nhdsLT (show a - 1 < a by linarith)
  rcases hd.lt_or_gt with h | h
  · obtain ⟨u, hu, huI⟩ := ((((Knot.eventually_sign hdf h0).2 h).1).and hR).exists
    obtain ⟨v, hv, hvI⟩ := ((((Knot.eventually_sign hdf h0).2 h).2).and hL).exists
    exact key u huI (v + 1) ⟨by linarith [hvI.1], by linarith [hvI.2]⟩ ⟨hu, by rwa [hper]⟩
  · obtain ⟨u, hu, huI⟩ := ((((Knot.eventually_sign hdf h0).1 h).1).and hR).exists
    obtain ⟨v, hv, hvI⟩ := ((((Knot.eventually_sign hdf h0).1 h).2).and hL).exists
    exact key (v + 1) ⟨by linarith [hvI.1], by linarith [hvI.2]⟩ u huI ⟨by rwa [hper], hu⟩

/-- A link that crosses the plane `x = 0` transversally at two parameters has one component that
does so; the others miss the plane. -/
theorem Link.exists_crossingComponent (M : Link)
    (hn : {p : Fin M.numComponents × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ M.curve p.1 p.2 0 = 0}.ncard = 2)
    (ht : ∀ i s, M.curve i s 0 = 0 → deriv (fun u => M.curve i u 0) s ≠ 0) :
    ∃ i, (∀ j ≠ i, ∀ t, M.curve j t 0 ≠ 0) ∧
      {s ∈ Ico (0 : ℝ) 1 | (M.componentKnot i).curve s 0 = 0}.ncard = 2 := by
  obtain ⟨p, q, hpq, hset⟩ := ncard_eq_two.1 hn
  have hmem : ∀ j t, M.curve j t 0 = 0 → ∃ k : ℤ, (j, t - k) = p ∨ (j, t - k) = q := fun j t h => by
    refine ⟨⌊t⌋, ?_⟩
    have h1 : (j, t - ⌊t⌋) ∈ ({p, q} : Set _) := hset ▸
      ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, by
        rw [show t - (⌊t⌋ : ℝ) = t - ⌊t⌋ * 1 by ring, (M.periodic j).sub_int_mul_eq]
        exact h⟩
    simpa using h1
  have hp : p.2 ∈ Ico (0 : ℝ) 1 ∧ M.curve p.1 p.2 0 = 0 := (Set.ext_iff.1 hset p).2 (by simp)
  have hq : q.2 ∈ Ico (0 : ℝ) 1 ∧ M.curve q.1 q.2 0 = 0 := (Set.ext_iff.1 hset q).2 (by simp)
  have hsame : q.1 = p.1 := by
    by_contra hne
    obtain ⟨t, htI, ht0⟩ := (M.componentKnot p.1).exists_second_zero (a := p.2) hp.2
      (ht _ _ hp.2)
    obtain ⟨k, e | e⟩ := hmem p.1 t ht0
    · have e2 : t - k = p.2 := congrArg Prod.snd e
      have h1 : ((0 : ℤ) : ℝ) < k := by push_cast; linarith [htI.1]
      have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [htI.2]
      rw [Int.cast_lt] at h1 h2
      omega
    · exact hne (congrArg Prod.fst e).symm
  refine ⟨p.1, fun j hj t h => ?_, ?_⟩
  · obtain ⟨k, e | e⟩ := hmem j t h
    · exact hj (congrArg Prod.fst e)
    · exact hj ((congrArg Prod.fst e).trans hsame)
  · rw [show {s ∈ Ico (0 : ℝ) 1 | (M.componentKnot p.1).curve s 0 = 0} = {p.2, q.2} from ?_]
    · exact ncard_pair fun e => hpq (Prod.ext hsame.symm e)
    · ext s
      constructor
      · rintro ⟨hs, h⟩
        rcases (Set.ext_iff.1 hset (p.1, s)).1 ⟨hs, h⟩ with e | e
        · exact Or.inl (congrArg Prod.snd e)
        · exact Or.inr (congrArg Prod.snd e)
      · rintro (rfl | rfl)
        · exact hp
        · exact ⟨hq.1, by simpa [componentKnot_curve, hsame] using hq.2⟩

/-- The components of a planar closure of one side: one closes the component crossing the plane,
each other one is, with another parameter, a component of that side. -/
theorem Link.exists_closureComponent {σ : ℝ} {M₁ M : Link} (h : IsPlanarClosure σ M₁ M)
    {i : Fin M.numComponents} (hoff : ∀ j ≠ i, ∀ t, M.curve j t 0 ≠ 0) (hσ : σ ≠ 0)
    (hpre : IsPreconnected (range (M.curve i) ∩ {p | 0 < σ * p 0}))
    (hne : (range (M.curve i) ∩ {p | 0 < σ * p 0}).Nonempty) :
    ∃ i₁, IsPlanarClosure σ (M₁.componentKnot i₁).1 (M.componentKnot i).1 ∧
      (∀ k ≠ i₁, ∃ j ≠ i, (∀ t, 0 < σ * M.curve j t 0) ∧
        ∃ g : CircleReparam, ∀ t, M₁.curve k (g.toFun t) = M.curve j t) ∧
      ∀ j ≠ i, (∀ t, 0 < σ * M.curve j t 0) → ∃ k ≠ i₁, range (M₁.curve k) = range (M.curve j) := by
  obtain ⟨hr, hd, hz, hm⟩ := h
  have hS : range (M.curve i) ∩ {p | 0 < σ * p 0} ⊆ M₁.image := fun q hq =>
    (hr.symm.le ⟨mem_iUnion.2 ⟨i, hq.1⟩, hq.2⟩).1
  obtain ⟨i₁, hi₁⟩ := M₁.exists_subset_range hpre hne hS
  obtain ⟨q₀, hq₀⟩ := hne
  have hsign : ∀ j ≠ i, ∀ t, 0 < σ * M.curve j t 0 → ∀ u, 0 < σ * M.curve j u 0 := by
    intro j hj t ht u
    by_contra! hu
    obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ u) (mem_univ t)
      (continuous_const.mul ((contDiff_euclidean.1 (M.smooth j) 0).continuous)).continuousOn
      ⟨hu, ht.le⟩
    exact hoff j hj w ((mul_eq_zero.1 hw).resolve_left hσ)
  have hshare : ∀ j ≠ i, ∀ k q, q ∈ range (M₁.curve k) → q ∈ range (M.curve j) → 0 < σ * q 0 →
      k ≠ i₁ ∧ range (M₁.curve k) = range (M.curve j) := by
    intro j hj k q hk hq h0
    obtain ⟨t, rfl⟩ := hq
    have e := Link.range_curve_eq_of_mem (M₁ := M₁) (fun p hp => by
      obtain ⟨u, rfl⟩ := hp
      exact (hr.symm.le ⟨mem_iUnion.2 ⟨j, mem_range_self u⟩, hsign j hj t h0 u⟩).1)
      hk (mem_range_self t)
    refine ⟨fun hki => ?_, e⟩
    subst hki
    obtain ⟨u, hu⟩ := e ▸ hi₁ hq₀
    obtain ⟨w, hw⟩ := hq₀.1
    exact hj (M.eq_imp _ _ _ _ (hu.trans hw.symm)).1
  have hrange : range (M₁.curve i₁) ∩ {p | 0 < σ * p 0} =
      range (M.curve i) ∩ {p | 0 < σ * p 0} := by
    refine Subset.antisymm (fun q hq => ?_) fun q hq => ⟨hi₁ hq, hq.2⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hr.le ⟨mem_iUnion.2 ⟨i₁, hq.1⟩, hq.2⟩).1
    by_cases hji : j = i
    · exact ⟨hji ▸ hj, hq.2⟩
    · exact absurd rfl (hshare j hji i₁ q hq.1 hj hq.2).1
  refine ⟨i₁, Knot.isPlanarClosure_iff.2 ⟨hrange, fun s t e => hd i₁ i s t e, hz i₁, hm i₁⟩,
    fun k hk => ?_, fun j hj hpos => ?_⟩
  · obtain ⟨s, hs⟩ := hm k
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hr.le ⟨mem_iUnion.2 ⟨k, mem_range_self s⟩, hs⟩).1
    obtain ⟨t, ht⟩ := hj
    have hji : j ≠ i := by
      rintro rfl
      obtain ⟨u, hu⟩ := hi₁ ⟨⟨t, rfl⟩, ht.symm ▸ hs⟩
      exact hk (M₁.eq_imp _ _ _ _ (hu.trans ht)).1.symm
    obtain ⟨-, e⟩ := hshare j hji k _ (mem_range_self s) ⟨t, ht⟩ hs
    have hpos : ∀ u, 0 < σ * M.curve j u 0 := hsign j hji t (ht.symm ▸ hs)
    obtain ⟨c, hc, hcd⟩ := hd k j s t ht.symm (hpos t)
    obtain ⟨g, hg⟩ := Knot.exists_reparam_eq_of_range_eq (K := M.componentKnot j)
      (K' := M₁.componentKnot k) (s₀ := t) (t₀ := s)
      (by simpa only [componentKnot_curve] using e.symm)
      ht (by
        rw [componentKnot_curve, componentKnot_curve, hcd]
        exact SameRay.sameRay_pos_smul_left _ hc)
    exact ⟨j, hji, hpos, g, fun u => (hg u).symm⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1
      (hr.symm.le ⟨mem_iUnion.2 ⟨j, mem_range_self 0⟩, hpos 0⟩).1
    exact ⟨k, hshare j hj k _ hk (mem_range_self 0) (hpos 0)⟩

/-- A plane sum of links is isotopic, summand by summand, to one with round legs: the crossing
component and those that close its halves are a plane sum of knots in normal form, and each other
component of a summand lies strictly on its side and is a component of the sum. -/
theorem Link.exists_normalForm_of_isPlaneSum {M₁ M₂ M : Link} (h : IsPlaneSum M₁ M₂ M) :
    ∃ (N₁ N₂ N : Link) (i₁ : Fin N₁.numComponents) (i₂ : Fin N₂.numComponents)
      (i : Fin N.numComponents) (δ : ℝ), M₁.IsIsotopic N₁ ∧ M₂.IsIsotopic N₂ ∧ M.IsIsotopic N ∧
      Tie.IsNormalForm (N₁.componentKnot i₁) (N₂.componentKnot i₂) (N.componentKnot i) δ ∧
      (∀ k ≠ i₁, (∀ t, N₁.curve k t 0 < 0) ∧ ∃ j ≠ i, N.curve j = N₁.curve k) ∧
      (∀ k ≠ i₂, (∀ t, 0 < N₂.curve k t 0) ∧ ∃ j ≠ i, N.curve j = N₂.curve k) ∧
      ∀ j ≠ i, (∃ k ≠ i₁, N₁.curve k = N.curve j) ∨ ∃ k ≠ i₂, N₂.curve k = N.curve j := by
  classical
  obtain ⟨hn, ht, hc₁, hc₂⟩ := h
  obtain ⟨i, hoff, hni⟩ := M.exists_crossingComponent hn ht
  set K := M.componentKnot i
  have hpre : ∀ σ : ℝ, σ ≠ 0 → IsPreconnected (range (M.curve i) ∩ {p | 0 < σ * p 0}) :=
    fun σ hσ => Knot.isPreconnected_side hσ K hni (ht i)
  obtain ⟨a, b, hab, hba, -, -, -, -, hpos, hneg⟩ := Knot.exists_updown K hni (ht i)
  obtain ⟨i₁, hk₁, hM₁, hj₁⟩ := Link.exists_closureComponent hc₁ hoff (by norm_num)
    (hpre _ (by norm_num))
    ⟨_, mem_range_self ((b + (a + 1)) / 2), by
      have h' : M.curve i ((b + (a + 1)) / 2) 0 < 0 := hneg _ ⟨by linarith, by linarith⟩
      simp only [mem_ofPred_eq]
      linarith⟩
  obtain ⟨i₂, hk₂, hM₂, hj₂⟩ := Link.exists_closureComponent hc₂ hoff one_ne_zero
    (hpre _ one_ne_zero)
    ⟨_, mem_range_self ((a + b) / 2), by
      have h' : 0 < M.curve i ((a + b) / 2) 0 := hpos _ ⟨by linarith, by linarith⟩
      simp only [mem_ofPred_eq]
      linarith⟩
  simp only [neg_mul, one_mul, neg_pos] at hM₁ hj₁ hM₂ hj₂
  let F : (Fin M.numComponents → Prop) → Set (EuclideanSpace ℝ (Fin 3)) := fun P =>
    ⋃ j ∈ {j | P j}, range (M.curve j)
  have hF : ∀ P, IsClosed (F P) := fun P =>
    (toFinite {j | P j}).isClosed_biUnion fun j _ => (M.isCompact_range_curve j).isClosed
  obtain ⟨A, B, L, δ, χ, Φ₁, Φ₂, g, g₁, g₂, hA, hB, hΦ₁, hΦ₂, hχ, hL, hN⟩ :=
    Knot.exists_normalForm_move (M₁ := M₁.componentKnot i₁) (M₂ := M₂.componentKnot i₂) (M := K)
      (Knot.isPlaneSum_iff.2 ⟨hni, ht i, hk₁, hk₂⟩)
      (hF fun j => ∀ t, M.curve j t 0 < 0)
      (by
        intro x hx
        obtain ⟨j, hj, t, rfl⟩ := mem_iUnion₂.1 hx
        exact hj t)
      (hF fun j => ∀ t, 0 < M.curve j t 0)
      (by
        intro x hx
        obtain ⟨j, hj, t, rfl⟩ := mem_iUnion₂.1 hx
        exact hj t)
  choose f₁ hf₁ hf₁s G₁ hG₁ using hM₁
  choose f₂ hf₂ hf₂s G₂ hG₂ using hM₂
  let H₁ : Fin M₁.numComponents → CircleReparam := fun k => if h : k = i₁ then g₁ else G₁ k h
  let H₂ : Fin M₂.numComponents → CircleReparam := fun k => if h : k = i₂ then g₂ else G₂ k h
  let H : Fin M.numComponents → CircleReparam := fun j => if j = i then g else .id
  let N₁ := (M₁.reparamComponents H₁).move Φ₁
  let N₂ := (M₂.reparamComponents H₂).move Φ₂
  let N := (M.reparamComponents H).move χ
  have eN : ∀ j, j ≠ i → ∀ t, N.curve j t = χ.toFun 1 (M.curve j t) := fun j hj t => by
    change χ.toFun 1 (M.curve j ((H j).toFun t)) = _
    simp only [H, if_neg hj]
    rfl
  have e₁ : ∀ k (hk : k ≠ i₁), N₁.curve k = N.curve (f₁ k hk) := fun k hk => funext fun t => by
    rw [eN _ (hf₁ k hk)]
    change Φ₁.toFun 1 (M₁.curve k ((H₁ k).toFun t)) = _
    simp only [H₁, dif_neg hk]
    rw [hG₁ k hk t]
    exact hΦ₁ _ (mem_biUnion (hf₁s k hk) (mem_range_self t))
  have e₂ : ∀ k (hk : k ≠ i₂), N₂.curve k = N.curve (f₂ k hk) := fun k hk => funext fun t => by
    rw [eN _ (hf₂ k hk)]
    change Φ₂.toFun 1 (M₂.curve k ((H₂ k).toFun t)) = _
    simp only [H₂, dif_neg hk]
    rw [hG₂ k hk t]
    exact hΦ₂ _ (mem_biUnion (hf₂s k hk) (mem_range_self t))
  refine ⟨N₁, N₂, N, i₁, i₂, i, δ,
    (M₁.isIsotopic_reparamComponents H₁).trans (Link.isIsotopic_move _ _),
    (M₂.isIsotopic_reparamComponents H₂).trans (Link.isIsotopic_move _ _),
    (M.isIsotopic_reparamComponents H).trans (Link.isIsotopic_move _ _),
    hN.congr_curve (funext fun t => ?_) (funext fun t => ?_) (funext fun t => ?_),
    fun k hk => ⟨fun t => ?_, f₁ k hk, hf₁ k hk, (e₁ k hk).symm⟩,
    fun k hk => ⟨fun t => ?_, f₂ k hk, hf₂ k hk, (e₂ k hk).symm⟩, fun j hj => ?_⟩
  · rw [← hA t]
    change Φ₁.toFun 1 (M₁.curve i₁ ((H₁ i₁).toFun t)) = _
    simp only [H₁, dif_pos]
    rfl
  · rw [← hB t]
    change Φ₂.toFun 1 (M₂.curve i₂ ((H₂ i₂).toFun t)) = _
    simp only [H₂, dif_pos]
    rfl
  · rw [hL t]
    change χ.toFun 1 (M.curve i ((H i).toFun t)) = _
    simp only [H, if_pos]
    rfl
  · rw [e₁ k hk, eN _ (hf₁ k hk), hχ]
    exact hf₁s k hk t
  · rw [e₂ k hk, eN _ (hf₂ k hk), hχ]
    exact hf₂s k hk t
  · rcases (hoff j hj 0).lt_or_gt with h0 | h0
    · obtain ⟨k, hk, e⟩ := hj₁ j hj fun u => by
        refine lt_of_not_ge fun hu => ?_
        obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : ℝ)) (mem_univ u)
          (contDiff_euclidean.1 (M.smooth j) 0).continuous.continuousOn ⟨h0.le, hu⟩
        exact hoff j hj w hw
      refine Or.inl ⟨k, hk, ?_⟩
      have : range (M.curve (f₁ k hk)) = range (M.curve j) := by
        rw [← e]
        ext p
        exact ⟨fun ⟨t, ht⟩ => ⟨_, (hG₁ k hk t).trans ht⟩, fun ⟨t, ht⟩ => by
          obtain ⟨s, rfl⟩ := (G₁ k hk).surjective t
          exact ⟨s, (hG₁ k hk s).symm.trans ht⟩⟩
      obtain ⟨s, hs⟩ := this.symm.le (mem_range_self 0)
      rw [e₁ k hk, (M.eq_imp _ _ _ _ hs).1]
    · obtain ⟨k, hk, e⟩ := hj₂ j hj fun u => by
        refine lt_of_not_ge fun hu => ?_
        obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ u) (mem_univ (0 : ℝ))
          (contDiff_euclidean.1 (M.smooth j) 0).continuous.continuousOn ⟨hu, h0.le⟩
        exact hoff j hj w hw
      refine Or.inr ⟨k, hk, ?_⟩
      have : range (M.curve (f₂ k hk)) = range (M.curve j) := by
        rw [← e]
        ext p
        exact ⟨fun ⟨t, ht⟩ => ⟨_, (hG₂ k hk t).trans ht⟩, fun ⟨t, ht⟩ => by
          obtain ⟨s, rfl⟩ := (G₂ k hk).surjective t
          exact ⟨s, (hG₂ k hk s).symm.trans ht⟩⟩
      obtain ⟨s, hs⟩ := this.symm.le (mem_range_self 0)
      rw [e₂ k hk, (M.eq_imp _ _ _ _ hs).1]

end Canon

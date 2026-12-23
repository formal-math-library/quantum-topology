/-
Places of least energy for a reduced pattern keep different points apart.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Energy

/-!
# Places of least energy

Points of one edge may be at one place as long as the places do not fall along the numbering. If
such places have least energy then the first variation at the top point of a common place is not
negative and at the bottom point not positive, while the angles grow from the bottom to the top.
So all arcs from a common place end at common places, and in a connected pattern either no two
points share a place or all points are in pairs. Exchanging the pairs would then move every point,
arc and curve, so the Euler characteristic would be even, but that of a disc is one.

## Main results

* `SmithConjecture.Engine.nonneg_of_minimal`: the first variation at a minimum.
* `SmithConjecture.Engine.not_isAcyclic_of_involution`: a disc has no free involution.
* `SmithConjecture.Engine.IsWeakPlacing.exists_pairing_of_minimal`: ties at a minimum pair all
  points.
* `SmithConjecture.Engine.IsWeakPlacing.isPlacing_of_minimal`: no common places at a minimum.
* `SmithConjecture.Engine.IsPlacing.gradient_eq_zero`: the first variation vanishes there.
-/

open Finset Filter Topology

noncomputable section

namespace SmithConjecture.Engine

open Canon Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {u : Finset V × ℤ → ℝ} {x z : Finset V × ℤ}

/-- A point whose place differs from that of every higher point of its edge. -/
def IsTop (P : K.Pattern) (u : Finset V × ℤ → ℝ) (x : Finset V × ℤ) : Prop :=
  ∀ z ∈ P.pts, z.1 = x.1 → x.2 < z.2 → u z ≠ u x

/-- A point whose place differs from that of every lower point of its edge. -/
def IsBottom (P : K.Pattern) (u : Finset V × ℤ → ℝ) (x : Finset V × ℤ) : Prop :=
  ∀ z ∈ P.pts, z.1 = x.1 → z.2 < x.2 → u z ≠ u x

/-- A place shared with another point. -/
def IsShared (P : K.Pattern) (u : Finset V × ℤ → ℝ) (x : Finset V × ℤ) : Prop :=
  ∃ z ∈ P.pts, z.1 = x.1 ∧ z.2 ≠ x.2 ∧ u z = u x

/-- Above every point its place has a top. -/
theorem exists_isTop (hx : x ∈ P.pts) :
    ∃ b ∈ P.pts, b.1 = x.1 ∧ u b = u x ∧ x.2 ≤ b.2 ∧ IsTop P u b := by
  classical
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image {z ∈ P.pts | z.1 = x.1 ∧ u z = u x} Prod.snd
    ⟨x, by simp [hx]⟩
  obtain ⟨hb, hbe, hbu⟩ := Finset.mem_filter.1 hb
  exact ⟨b, hb, hbe, hbu, hmax x (by simp [hx]), fun z hz he hlt hu => hlt.not_ge
    (hmax z (Finset.mem_filter.2 ⟨hz, he.trans hbe, hu.trans hbu⟩))⟩

/-- Below every point its place has a bottom. -/
theorem exists_isBottom (hx : x ∈ P.pts) :
    ∃ a ∈ P.pts, a.1 = x.1 ∧ u a = u x ∧ a.2 ≤ x.2 ∧ IsBottom P u a := by
  classical
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image {z ∈ P.pts | z.1 = x.1 ∧ u z = u x} Prod.snd
    ⟨x, by simp [hx]⟩
  obtain ⟨ha, hae, hau⟩ := Finset.mem_filter.1 ha
  exact ⟨a, ha, hae, hau, hmin x (by simp [hx]), fun z hz he hlt hu => hlt.not_ge
    (hmin z (Finset.mem_filter.2 ⟨hz, he.trans hae, hu.trans hau⟩))⟩

/-- Small changes keep weak places where they separate no points in the wrong order. -/
theorem IsWeakPlacing.eventually_add (hu : IsWeakPlacing P u) (c : Finset V × ℤ → ℝ)
    (hc : ∀ p ∈ P.pts, ∀ q ∈ P.pts, p.1 = q.1 → p.2 < q.2 → u p = u q → c p ≤ c q) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsWeakPlacing P fun p => u p + η * c p := by
  have lim : ∀ p, Tendsto (fun η : ℝ => u p + η * c p) (𝓝[>] 0) (𝓝 (u p)) := fun p =>
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have h₁ : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ P.pts, 0 < u p + η * c p ∧ u p + η * c p < 1 := by
    rw [Filter.eventually_all_finset]
    exact fun p hp => ((lim p).eventually_const_lt (hu.pos p hp)).and
      ((lim p).eventually_lt_const (hu.lt_one p hp))
  have h₂ : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ P.pts, ∀ q ∈ P.pts, p.1 = q.1 → p.2 < q.2 →
      u p + η * c p ≤ u q + η * c q := by
    simp only [Filter.eventually_all_finset, Filter.eventually_imp_distrib_left]
    intro p hp q hq he hlt
    rcases (hu.mono p hp q hq he hlt).lt_or_eq with h | h
    · exact ((lim p).eventually_lt (lim q) h).mono fun η => le_of_lt
    · filter_upwards [self_mem_nhdsWithin] with η hη
      rw [h]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hc p hp q hq he hlt h)
        (le_of_lt hη)) _
  filter_upwards [h₁, h₂] with η a b
  exact ⟨fun p hp => (a p hp).1, fun p hp => (a p hp).2, b⟩

/-- **The first variation at a minimum**: it is not negative in any direction that keeps weak
places. -/
theorem nonneg_of_minimal (hR : HasNoReturn P) (hu : IsWeakPlacing P u) (c : Finset V × ℤ → ℝ)
    (h : ∀ᶠ η in 𝓝[>] (0 : ℝ), energy P u ≤ energy P fun p => u p + η * c p) :
    0 ≤ ∑ p ∈ P.pts, c p * gradient P u p := by
  obtain ⟨C, hC⟩ := energy_add_le hR hu c
  set G := ∑ p ∈ P.pts, c p * gradient P u p
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 ≤ G + η * C := by
    filter_upwards [h, nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with η h₁ h₂ (hη : 0 < η)
    have : 0 ≤ η * (G + η * C) := by linarith
    exact nonneg_of_mul_nonneg_right this hη
  exact ge_of_tendsto ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
    nhdsWithin_le_nhds : Tendsto (fun η : ℝ => G + η * C) (𝓝[>] 0) (𝓝 G)) hev

/-- At a minimum the variation at a top is not negative. -/
theorem gradient_nonneg_of_isTop (hR : HasNoReturn P) (hu : IsWeakPlacing P u)
    (hmin : ∀ v, IsWeakPlacing P v → energy P u ≤ energy P v) (hx : x ∈ P.pts)
    (h : IsTop P u x) : 0 ≤ gradient P u x := by
  classical
  have := nonneg_of_minimal hR hu (fun p => if p = x then 1 else 0)
    ((hu.eventually_add _ fun p _ q hq he hlt hpq => ?_).mono fun η hη => hmin _ hη)
  · simpa [hx] using this
  · by_cases hp : p = x
    · subst hp
      exact absurd hpq.symm (h q hq he.symm hlt)
    · rw [if_neg hp]
      split_ifs <;> norm_num

/-- At a minimum the variation at a bottom is not positive. -/
theorem gradient_nonpos_of_isBottom (hR : HasNoReturn P) (hu : IsWeakPlacing P u)
    (hmin : ∀ v, IsWeakPlacing P v → energy P u ≤ energy P v) (hx : x ∈ P.pts)
    (h : IsBottom P u x) : gradient P u x ≤ 0 := by
  classical
  have := nonneg_of_minimal hR hu (fun p => if p = x then -1 else 0)
    ((hu.eventually_add _ fun p hp q _ he hlt hpq => ?_).mono fun η hη => hmin _ hη)
  · simpa [hx] using this
  · by_cases hq : q = x
    · subst hq
      exact absurd hpq (h p hp he hlt)
    · rw [if_neg hq]
      split_ifs <;> norm_num

/-- At a minimum all arcs in a triangle from one place end at one place. -/
theorem partner_fst_eq_of_shared (hR : HasNoReturn P) (hu : IsWeakPlacing P u)
    (hmin : ∀ v, IsWeakPlacing P v → energy P u ≤ energy P v) {F : Finset V}
    (hx : P.IsIncidence F x) (hz : P.IsIncidence F z) (he : x.1 = z.1) (hxz : u x = u z) :
    (P.partner F x).1 = (P.partner F z).1 ∧ u (P.partner F x) = u (P.partner F z) := by
  wlog hlt : x.2 < z.2 generalizing x z
  · rcases (not_lt.1 hlt).lt_or_eq with h | h
    · exact ⟨(this hz hx he.symm hxz.symm h).1.symm, (this hz hx he.symm hxz.symm h).2.symm⟩
    · rw [Prod.ext he h.symm]
      exact ⟨rfl, rfl⟩
  obtain ⟨a, ha, hae, hau, hax, hab⟩ := exists_isBottom (u := u) hx.2.1
  obtain ⟨b, hb, hbe, hbu, hzb, hbt⟩ := exists_isTop (u := u) hz.2.1
  have hlt' : a.2 < b.2 := hax.trans_lt (hlt.trans_le hzb)
  have heab : a.1 = b.1 := hae.trans (he.trans hbe.symm)
  have huab : u a = u b := hau.trans (hxz.trans hbu.symm)
  have inc : ∀ {G p}, p ∈ P.pts → G ∈ K.trianglesAt p.1 → P.IsIncidence G p := fun hp hG =>
    Pattern.isIncidence_of_mem_trianglesAt hp hG
  have hF : F ∈ K.trianglesAt x.1 := Finset.mem_filter.2 ⟨hx.1, hx.2.2⟩
  have hle : ∀ G ∈ K.trianglesAt a.1,
      tangent u G a (P.partner G a) ≤ tangent u G b (P.partner G b) := fun G hG =>
    (tangent_le_tangent hR hu (inc ha hG) (inc hb (heab ▸ hG)) heab hlt' huab).1
  have hsum : ∑ G ∈ K.trianglesAt a.1, tangent u G b (P.partner G b) ≤
      ∑ G ∈ K.trianglesAt a.1, tangent u G a (P.partner G a) := by
    have h₁ := gradient_nonpos_of_isBottom hR hu hmin ha hab
    have h₂ := gradient_nonneg_of_isTop hR hu hmin hb hbt
    rw [gradient, huab] at h₁
    rw [gradient, ← heab] at h₂
    linarith
  have hFa : F ∈ K.trianglesAt a.1 := hae.symm ▸ hF
  have hT : tangent u F a (P.partner F a) = tangent u F b (P.partner F b) :=
    (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) hsum) F hFa
  have hia := inc ha hFa
  have hib := inc hb (heab ▸ hFa)
  have low : tangent u F a (P.partner F a) ≤ tangent u F x (P.partner F x) := by
    rcases hax.lt_or_eq with h | h
    · exact (tangent_le_tangent hR hu hia hx hae h hau).1
    · rw [Prod.ext hae h]
  have high : tangent u F z (P.partner F z) ≤ tangent u F b (P.partner F b) := by
    rcases hzb.lt_or_eq with h | h
    · exact (tangent_le_tangent hR hu hz hib hbe.symm h hbu.symm).1
    · rw [Prod.ext hbe h.symm]
  have main := tangent_le_tangent hR hu hx hz he hlt hxz
  exact main.2 (le_antisymm main.1 (by linarith))

/-- The other end from a bottom or a top is a bottom or a top. -/
theorem isBottom_or_isTop_partner (hR : HasNoReturn P) (hu : IsWeakPlacing P u)
    (hmin : ∀ v, IsWeakPlacing P v → energy P u ≤ energy P v) {F : Finset V}
    (hx : P.IsIncidence F x) (h : IsBottom P u x ∨ IsTop P u x) :
    IsBottom P u (P.partner F x) ∨ IsTop P u (P.partner F x) := by
  by_contra hno
  simp only [IsBottom, IsTop, not_or, not_forall, not_not] at hno
  obtain ⟨⟨w, hw, hwe, hwlt, hwu⟩, w', hw', hwe', hwlt', hwu'⟩ := hno
  have hp := hx.partner
  have hiw : P.IsIncidence F w := ⟨hx.1, hw, hwe ▸ hp.2.2⟩
  have hiw' : P.IsIncidence F w' := ⟨hx.1, hw', hwe' ▸ hp.2.2⟩
  have e := partner_fst_eq_of_shared hR hu hmin hiw hp hwe hwu
  have e' := partner_fst_eq_of_shared hR hu hmin hiw' hp hwe' hwu'
  rw [hx.partner_partner] at e e'
  have i₁ := hR.partner_lt_iff hiw hp hwe (by rw [hx.partner_partner]; exact e.1) hwlt
  have i₂ := hR.partner_lt_iff hp hiw' hwe'.symm
    (by rw [hx.partner_partner]; exact e'.1.symm) hwlt'
  rw [hx.partner_partner, e.1, hwe] at i₁
  rw [hx.partner_partner] at i₂
  have n₁ : (P.partner F w).2 ≠ x.2 := fun h => hwlt.ne (congrArg Prod.snd
    (hiw.partner_inj hp (show P.partner F w = P.partner F (P.partner F x) by
      rw [hx.partner_partner]; exact Prod.ext e.1 h)))
  have n₂ : (P.partner F w').2 ≠ x.2 := fun h => hwlt'.ne' (congrArg Prod.snd
    (hiw'.partner_inj hp (show P.partner F w' = P.partner F (P.partner F x) by
      rw [hx.partner_partner]; exact Prod.ext e'.1 h)))
  have m₁ := hiw.partner.2.1
  have m₂ := hiw'.partner.2.1
  rcases h with h | h
  · have a₁ : ¬ (P.partner F w).2 < x.2 := fun hl => h _ m₁ e.1 hl e.2
    exact a₁ (i₁.2 (i₂.1 ((n₂.lt_or_gt).resolve_left fun hl => h _ m₂ e'.1 hl e'.2)))
  · have a₂ : ¬ x.2 < (P.partner F w').2 := fun hl => h _ m₂ e'.1 hl e'.2
    exact a₂ (i₂.2 (i₁.1 ((n₁.lt_or_gt).resolve_right fun hl => h _ m₁ e.1 hl e.2)))

/-- **A disc has no free involution**: no acyclic connected reduced pattern with boundary has an
exchange of points of the same edges that commutes with the arcs and fixes none. -/
theorem not_isAcyclic_of_involution (hK : K.IsPseudoManifold) (hR : P.IsReduced)
    (hc : P.IsConnected) (hb : ∃ F x, P.IsIncidence F x ∧ (K.tetsAt F).card = 1)
    (σ : Finset V × ℤ → Finset V × ℤ) (hσ : ∀ x ∈ P.pts, σ x ∈ P.pts ∧ (σ x).1 = x.1 ∧ σ x ≠ x ∧
      σ (σ x) = x)
    (hcomm : ∀ F x, P.IsIncidence F x → σ (P.partner F x) = P.partner F (σ x)) :
    ¬ P.IsAcyclic := by
  classical
  intro hP
  have even : ∀ {α : Type _} (S : Finset α) (g : α → α), (∀ a ∈ S, g a ∈ S) →
      (∀ a ∈ S, g a ≠ a) → (∀ a ∈ S, g (g a) = a) → (S.card : ZMod 2) = 0 := by
    intro α S g h₁ h₂ h₃
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact Finset.sum_involution (fun a _ => g a) (fun _ _ => CharTwo.add_self_eq_zero _)
      (fun a ha _ => h₂ a ha) h₁ h₃
  have hpts : (P.pts.card : ZMod 2) = 0 :=
    even _ σ (fun x hx => (hσ x hx).1) (fun x hx => (hσ x hx).2.2.1) fun x hx => (hσ x hx).2.2.2
  have hinc : ∀ {F x}, P.IsIncidence F x → P.IsIncidence F (σ x) := fun {F x} hi =>
    ⟨hi.1, (hσ x hi.2.1).1, (hσ x hi.2.1).2.1.symm ▸ hi.2.2⟩
  have harcs : (P.arcs.card : ZMod 2) = 0 := by
    let rep := fun q : Finset V × (Finset V × ℤ) =>
      if q ∈ P.arcs then q else (q.1, P.partner q.1 q.2)
    have hrep : ∀ {F x}, P.IsIncidence F x → rep (F, x) ∈ P.arcs ∧
        (rep (F, x) = (F, x) ∨ rep (F, x) = (F, P.partner F x)) := by
      intro F x hi
      dsimp only [rep]
      split_ifs with h
      exacts [⟨h, Or.inl rfl⟩, ⟨(Pattern.mem_arcs_partner_iff hi).2 h, Or.inr rfl⟩]
    refine even _ (fun q => rep (q.1, σ q.2)) ?_ ?_ ?_ <;> rintro ⟨F, x⟩ hq
    all_goals
      have hi := Pattern.mem_incidences.1 (Finset.mem_filter.1 hq).1
      obtain ⟨hm, h | h⟩ := hrep (hinc hi)
    · exact hm
    · exact hm
    · rw [h]
      exact fun e => (hσ x hi.2.1).2.2.1 (congrArg Prod.snd e)
    · rw [h]
      intro e
      refine hR.partner_fst_ne (hinc hi) ?_
      exact (congrArg Prod.fst (congrArg Prod.snd e)).trans (hσ x hi.2.1).2.1.symm
    · simp only [h, (hσ x hi.2.1).2.2.2, rep, hq, if_true]
    · have e : σ (P.partner F (σ x)) = P.partner F x := by
        rw [hcomm F _ (hinc hi), (hσ x hi.2.1).2.2.2]
      have : (F, P.partner F x) ∉ P.arcs := fun h' =>
        (Pattern.mem_arcs_partner_iff hi).1 h' hq
      simp only [h, e, rep, this, if_false, hi.partner_partner]
  have hcurves : ∀ s ∈ K.tets, ((P.curvesIn s).card : ZMod 2) = 0 := by
    intro s hs
    have hclosed : ∀ {C}, P.IsClosedIn s C → P.IsClosedIn s (C.image σ) := fun {C} hC => by
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy F hF hFs => ?_⟩ <;>
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      · exact (hσ x (hC.mem_pts x hx)).1
      · exact (hσ x (hC.mem_pts x hx)).2.1.symm ▸ hC.subset x hx
      · rw [(hσ x (hC.mem_pts x hx)).2.1] at hF
        rw [← hcomm F x (Pattern.isIncidence_of_mem_trianglesAt (hC.mem_pts x hx) hF)]
        exact Finset.mem_image_of_mem σ (hC.partner_mem x hx F hF hFs)
    have himage : ∀ (x : P.ptsIn s) (h : σ x.1 ∈ P.ptsIn s),
        (P.curve hs x).image σ = P.curve hs ⟨σ x.1, h⟩ := by
      intro x h
      have hback := (hclosed (Pattern.isClosedIn_curve hs ⟨σ x.1, h⟩)).curve_subset hs
        (x := x) (Finset.mem_image.2 ⟨σ x.1, Pattern.self_mem_curve hs _,
          (hσ x.1 (Finset.mem_filter.1 x.2).1).2.2.2⟩)
      refine Finset.Subset.antisymm (fun y hy => ?_) ((hclosed (Pattern.isClosedIn_curve hs x)
        ).curve_subset hs (Finset.mem_image_of_mem σ (Pattern.self_mem_curve hs x)))
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hback hw)
      rwa [(hσ v ((Pattern.isClosedIn_curve hs _).mem_pts v hv)).2.2.2]
    refine even _ (fun C => C.image σ) ?_ ?_ ?_ <;> intro C hC <;>
      obtain ⟨x, rfl⟩ := (Pattern.mem_curvesIn hs).1 hC
    all_goals
      obtain ⟨hx, hxs⟩ := Finset.mem_filter.1 x.2
      have h : σ x.1 ∈ P.ptsIn s :=
        Finset.mem_filter.2 ⟨(hσ x hx).1, (hσ x hx).2.1.symm ▸ hxs⟩
    · rw [himage x h]
      exact (Pattern.mem_curvesIn hs).2 ⟨_, rfl⟩
    · rw [himage x h]
      intro e
      obtain ⟨_, hxy⟩ := Pattern.mem_curve.1 (e ▸ Pattern.self_mem_curve hs ⟨σ x.1, h⟩ :
        σ x.1 ∈ P.curve hs x)
      exact (hσ x hx).2.2.1 (congrArg Subtype.val
        (hR s hs _ _ hxy (hσ x hx).2.1.symm)).symm
    · rw [Finset.image_image]
      refine Finset.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
        rwa [Function.comp_apply, (hσ w ((Pattern.isClosedIn_curve hs x).mem_pts w hw)).2.2.2]
      · exact Finset.mem_image.2
          ⟨y, hy, (hσ y ((Pattern.isClosedIn_curve hs x).mem_pts y hy)).2.2.2⟩
  have h := congrArg (fun n : ℤ => (n : ZMod 2))
    ((hc.isAcyclic_iff_eulerChar_eq_one hK hb).1 hP)
  simp only [Pattern.eulerChar, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_sum,
    Int.cast_one, hpts, harcs, Finset.sum_eq_zero hcurves, sub_zero, add_zero] at h
  exact absurd h (by decide)

/-- At a minimum of a connected reduced pattern the points are in pairs at common places as soon
as two of them share one. -/
theorem IsWeakPlacing.exists_pairing_of_minimal (hR : HasNoReturn P) (hc : P.IsConnected)
    (hu : IsWeakPlacing P u) (hmin : ∀ v, IsWeakPlacing P v → energy P u ≤ energy P v)
    (hties : ¬ IsPlacing P u) :
    ∃ σ : Finset V × ℤ → Finset V × ℤ, ∀ y ∈ P.pts,
      σ y ∈ P.pts ∧ (σ y).1 = y.1 ∧ (σ y).2 ≠ y.2 ∧ u (σ y) = u y ∧
        ∀ z ∈ P.pts, z.1 = y.1 → z.2 ≠ y.2 → u z = u y → z = σ y := by
  classical
  obtain ⟨p, hp, q, hq, he, hlt, hpq⟩ :
      ∃ p ∈ P.pts, ∃ q ∈ P.pts, p.1 = q.1 ∧ p.2 < q.2 ∧ u p = u q := by
    by_contra hno
    push Not at hno
    exact hties ⟨hu.pos, hu.lt_one, fun p hp q hq he hlt =>
      (hu.mono p hp q hq he hlt).lt_of_ne (hno p hp q hq he hlt)⟩
  have const : ∀ S : Finset V × ℤ → Prop,
      (∀ F x, P.IsIncidence F x → S x → S (P.partner F x)) →
        ∀ x ∈ P.pts, S x → ∀ y ∈ P.pts, S y := by
    intro S hS x hx hSx y hy
    have := hc.2 (fun z => if S z then 1 else 0) (fun F z hi => if_congr
      ⟨fun h => by simpa [hi.partner_partner] using hS F _ hi.partner h, hS F z hi⟩ rfl rfl)
      x hx y hy
    by_contra hn
    simp [hSx, hn] at this
  have shared : ∀ y ∈ P.pts, IsShared P u y := by
    refine const _ (fun F x hi hs => ?_) p hp ⟨q, hq, he.symm, hlt.ne', hpq.symm⟩
    obtain ⟨z, hz, hze, hzne, hzu⟩ := hs
    have hiz : P.IsIncidence F z := ⟨hi.1, hz, hze ▸ hi.2.2⟩
    have e := partner_fst_eq_of_shared hR hu hmin hiz hi hze hzu
    exact ⟨_, hiz.partner.2.1, e.1, fun h => hzne (congrArg Prod.snd
      (hiz.partner_inj hi (Prod.ext e.1 h))), e.2⟩
  obtain ⟨a, hap, -, -, -, hab⟩ := exists_isBottom (u := u) hp
  have extreme : ∀ y ∈ P.pts, IsBottom P u y ∨ IsTop P u y :=
    const _ (fun F x hi h => isBottom_or_isTop_partner hR hu hmin hi h) a hap (Or.inl hab)
  choose! σ hσ hσe hσn hσu using shared
  have unique : ∀ y ∈ P.pts, ∀ z ∈ P.pts, z.1 = y.1 → z.2 ≠ y.2 → u z = u y → z = σ y := by
    intro y hy z hz hze hzn hzu
    by_contra hne
    have hne' : z.2 ≠ (σ y).2 := fun h => hne (Prod.ext (hze.trans (hσe y hy).symm) h)
    have := hσn y hy
    have between : ∀ r ∈ P.pts, ∀ s ∈ P.pts, ∀ t ∈ P.pts, r.1 = s.1 → t.1 = s.1 → u r = u s →
        u t = u s → r.2 < s.2 → s.2 < t.2 → False := fun r hr s hs t ht er et ur ut l₁ l₂ => by
      rcases extreme s hs with h | h
      exacts [h r hr er l₁ ur, h t ht et l₂ ut]
    rcases hzn.lt_or_gt with h₁ | h₁ <;> rcases this.lt_or_gt with h₂ | h₂ <;>
      rcases hne'.lt_or_gt with h₃ | h₃ <;>
      first
        | exact between z hz y hy (σ y) (hσ y hy) hze (hσe y hy) hzu (hσu y hy) h₁ h₂
        | exact between (σ y) (hσ y hy) y hy z hz (hσe y hy) hze (hσu y hy) hzu h₂ h₁
        | exact between z hz (σ y) (hσ y hy) y hy (hze.trans (hσe y hy).symm) (hσe y hy).symm
            (hzu.trans (hσu y hy).symm) (hσu y hy).symm h₃ h₂
        | exact between y hy (σ y) (hσ y hy) z hz (hσe y hy).symm (hze.trans (hσe y hy).symm)
            (hσu y hy).symm (hzu.trans (hσu y hy).symm) h₂ h₃
        | exact between (σ y) (hσ y hy) z hz y hy ((hσe y hy).trans hze.symm) hze.symm
            ((hσu y hy).trans hzu.symm) hzu.symm h₃ h₁
        | exact between y hy z hz (σ y) (hσ y hy) hze.symm ((hσe y hy).trans hze.symm) hzu.symm
            ((hσu y hy).trans hzu.symm) h₁ h₃
  exact ⟨σ, fun y hy => ⟨hσ y hy, hσe y hy, hσn y hy, hσu y hy, unique y hy⟩⟩

/-- **No common places at a minimum**, in a connected reduced acyclic pattern with boundary. -/
theorem IsWeakPlacing.isPlacing_of_minimal (hK : K.IsPseudoManifold) (hR : P.IsReduced)
    (hc : P.IsConnected) (ha : P.IsAcyclic)
    (hb : ∃ F x, P.IsIncidence F x ∧ (K.tetsAt F).card = 1) (hu : IsWeakPlacing P u)
    (hmin : ∀ v, IsWeakPlacing P v → energy P u ≤ energy P v) : IsPlacing P u := by
  classical
  by_contra hties
  obtain ⟨σ, hσ⟩ := hu.exists_pairing_of_minimal hR.hasNoReturn hc hmin hties
  refine not_isAcyclic_of_involution hK hR hc hb σ (fun y hy => ?_) (fun F y hi => ?_) ha
  · obtain ⟨hσy, hσe, hσn, hσu, -⟩ := hσ y hy
    exact ⟨hσy, hσe, fun h => hσn (congrArg Prod.snd h),
      ((hσ _ hσy).2.2.2.2 y hy hσe.symm hσn.symm hσu.symm).symm⟩
  obtain ⟨hσy, hσe, hσn, hσu, -⟩ := hσ y hi.2.1
  have hiσ : P.IsIncidence F (σ y) := ⟨hi.1, hσy, hσe.symm ▸ hi.2.2⟩
  have e := partner_fst_eq_of_shared hR.hasNoReturn hu hmin hiσ hi hσe hσu
  exact ((hσ _ hi.partner.2.1).2.2.2.2 _ hiσ.partner.2.1 e.1 (fun h => hσn (congrArg Prod.snd
    (hiσ.partner_inj hi (Prod.ext e.1 h)))) e.2).symm

/-- Small changes keep placings. -/
theorem IsPlacing.eventually_add (hu : IsPlacing P u) (c : Finset V × ℤ → ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsPlacing P fun p => u p + η * c p := by
  have lim : ∀ p, Tendsto (fun η : ℝ => u p + η * c p) (𝓝[>] 0) (𝓝 (u p)) := fun p =>
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have h₁ : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ P.pts, (0 < u p + η * c p ∧ u p + η * c p < 1) ∧
      ∀ q ∈ P.pts, p.1 = q.1 → p.2 < q.2 → u p + η * c p < u q + η * c q := by
    simp only [Filter.eventually_all_finset, Filter.eventually_and,
      Filter.eventually_imp_distrib_left]
    exact fun p hp => ⟨⟨(lim p).eventually_const_lt (hu.pos p hp),
      (lim p).eventually_lt_const (hu.lt_one p hp)⟩,
      fun q hq he hl => (lim p).eventually_lt (lim q) (hu.strictMono p hp q hq he hl)⟩
  filter_upwards [h₁] with η h
  exact ⟨fun p hp => (h p hp).1.1, fun p hp => (h p hp).1.2, fun p hp => (h p hp).2⟩

/-- At a minimum without common places the first variation vanishes. -/
theorem IsPlacing.gradient_eq_zero (hR : HasNoReturn P) (hu : IsPlacing P u)
    (hmin : ∀ v, IsPlacing P v → energy P u ≤ energy P v) (hx : x ∈ P.pts) :
    gradient P u x = 0 := by
  classical
  have key : ∀ c : Finset V × ℤ → ℝ, 0 ≤ ∑ p ∈ P.pts, c p * gradient P u p := fun c =>
    nonneg_of_minimal hR hu.weak c ((hu.eventually_add c).mono fun η hη => hmin _ hη)
  have a := key fun p => if p = x then 1 else 0
  have b := key fun p => if p = x then -1 else 0
  simp [hx] at a b
  linarith

end SmithConjecture.Engine

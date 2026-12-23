/-
Rims of patterns that stay in a corridor of boundary triangles.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Least
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Strips

/-!
# A rim in a corridor

A normal curve on the boundary which crosses each edge at most once runs through a corridor of
boundary triangles: the edges that it crosses, each with an end on the left of the curve.  An
acyclic pattern whose points on the boundary lie on those edges only, oddly many on some set of
boundary edges, contains one whose rim is that curve: exactly one point on each edge of the corridor
and none on the other boundary edges.  For, after reduction, the points nearest to the left form a
closed rim, which bounds a part of the surface.  So a disc whose rim is only known to stay near a
prescribed longitude gives a pattern with that longitude as its rim, without any classification of
curves on the torus.

## Main definitions

* `LowDimensionalTopology.IsCorridor`: the edges of a corridor with their left ends.

## Main results

* `LowDimensionalTopology.exists_rim_once`.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

namespace LowDimensionalTopology

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}

/-- The point `z` lies on the edge of `x`, strictly nearer than `x` to the end `a` of that edge. -/
def IsNearer (a : V) (z x : Finset V × ℤ) : Prop :=
  z.1 = x.1 ∧ if ∀ c ∈ x.1, a ≤ c then z.2 < x.2 else x.2 < z.2

/-- Edges that form a corridor in the boundary, each with its end on the left: a boundary triangle
at one of them has exactly one other, at a common corner the two agree whether it is on the left,
and the corridor is connected. -/
structure IsCorridor (K : TetraComplex V) (E : Finset (Finset V)) (l : Finset V → V) : Prop where
  left_mem : ∀ e ∈ E, l e ∈ e
  card_eq_two : ∀ e ∈ E, e.card = 2
  isBoundaryEdge : ∀ e ∈ E, K.IsBoundaryEdge e
  other_unique : ∀ F, K.IsBoundaryTriangle F → ∀ e ∈ E, e ⊆ F → ∀ e' ∈ E, e' ⊆ F → e' ≠ e →
    ∀ e'' ∈ E, e'' ⊆ F → e'' ≠ e → e'' = e'
  left_agree : ∀ F, K.IsBoundaryTriangle F → ∀ e ∈ E, e ⊆ F → ∀ e' ∈ E, e' ⊆ F → e' ≠ e →
    ∀ a ∈ e, a ∈ e' → (l e = a ↔ l e' = a)
  connected : ∀ f : Finset V → Bool, (∀ F, K.IsBoundaryTriangle F → ∀ e ∈ E, e ⊆ F →
    ∀ e' ∈ E, e' ⊆ F → f e = f e') → ∀ e ∈ E, ∀ e' ∈ E, f e = f e'

/-- Nearer to one end of an edge is farther from the other. -/
theorem isNearer_other {a b : V} (hab : a ≠ b) {z x : Finset V × ℤ} (hx : x.1 = {a, b}) :
    IsNearer b z x ↔ z.1 = x.1 ∧ IsNearer a x z := by
  unfold IsNearer
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨hz, hz.symm, ?_⟩
    rw [hz]
    rcases hab.lt_or_gt with h' | h'
    · rw [if_pos fun c hc => by
        rw [hx, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> simp [h'.le]]
      rwa [if_neg fun hb => (hb a (by simp [hx])).not_gt h'] at h
    · rw [if_neg fun hb => (hb b (by simp [hx])).not_gt h']
      rwa [if_pos fun c hc => by
        rw [hx, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> simp [h'.le]] at h
  · rintro ⟨hz, -, h⟩
    refine ⟨hz, ?_⟩
    rw [hz] at h
    rcases hab.lt_or_gt with h' | h'
    · rw [if_neg fun hb => (hb a (by simp [hx])).not_gt h']
      rwa [if_pos fun c hc => by
        rw [hx, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> simp [h'.le]] at h
    · rw [if_pos fun c hc => by
        rw [hx, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> simp [h'.le]]
      rwa [if_neg fun hb => (hb b (by simp [hx])).not_gt h'] at h

/-- Two arcs of a reduced pattern between the same two sides of a triangle keep their order from
the common corner. -/
theorem isNearer_partner (hR : P.IsReduced) {F : Finset V} {x z : Finset V × ℤ}
    (hx : P.IsIncidence F x) (hz : P.IsIncidence F z) {a : V} (hax : a ∈ x.1)
    (hap : a ∈ (P.partner F x).1) (hp : (P.partner F z).1 = (P.partner F x).1)
    (hzx : IsNearer a z x) : IsNearer a (P.partner F z) (P.partner F x) := by
  obtain ⟨hz1, hzx2⟩ := hzx
  have hne := hR.partner_fst_ne hx
  have hlt : ∀ u v, P.IsIncidence F u → P.IsIncidence F v → u.1 = x.1 → v.1 = x.1 →
      (P.partner F u).1 = (P.partner F x).1 → (P.partner F v).1 = (P.partner F x).1 → u.2 < v.2 →
      ((P.partner F u).2 < (P.partner F v).2 ↔
        descent F x.1 + descent F (P.partner F x).1 = 1) := fun u v hu hv h₁ h₂ h₃ h₄ h => by
    rw [← h₁, ← h₃]
    exact partner_lt_iff hR hu hv (h₁.trans h₂.symm) (h₃.trans h₄.symm) h
  -- the common corner is the lesser end of both sides or of neither exactly when the sum is one
  obtain ⟨b, hab, hxb⟩ : ∃ b, a ≠ b ∧ x.1 = {a, b} :=
    let ⟨b, hb⟩ := Finset.card_eq_one.1 (show (x.1.erase a).card = 1 by
      rw [Finset.card_erase_of_mem hax, P.card_fst hx.2.1])
    ⟨b, (Finset.mem_erase.1 (hb.symm ▸ Finset.mem_singleton_self b)).1.symm, by
      rw [← Finset.insert_erase hax, hb]⟩
  obtain ⟨c, hac, hyc⟩ : ∃ c, a ≠ c ∧ (P.partner F x).1 = {a, c} :=
    let ⟨c, hc⟩ := Finset.card_eq_one.1 (show ((P.partner F x).1.erase a).card = 1 by
      rw [Finset.card_erase_of_mem hap, P.card_fst hx.partner.2.1])
    ⟨c, (Finset.mem_erase.1 (hc.symm ▸ Finset.mem_singleton_self c)).1.symm, by
      rw [← Finset.insert_erase hap, hc]⟩
  have hbc : b ≠ c := fun e => hne (by rw [hxb, hyc, e])
  have hF : F = {a, b, c} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (hx.2.2 hax) (Finset.insert_subset (hx.2.2 (by simp [hxb]))
      (Finset.singleton_subset_iff.2 (hx.partner.2.2 (by simp [hyc])))))
    (by rw [card_of_mem_triangles hx.1, Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_pair hbc])).symm
  have hdiff : ∀ u v : V, u ≠ a → u ≠ v → F = {a, v, u} → F \ {a, v} = {u} := fun u v h₁ h₂ h => by
    rw [h]
    ext d
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro rfl
      exact ⟨.inr (.inr rfl), fun h => h.elim h₁ h₂⟩
  have dx : descent F x.1 = (if a < c then 1 else 0) + if b < c then 1 else 0 := by
    rw [hxb, descent, hdiff c b hac.symm hbc.symm hF, Finset.sum_singleton, Finset.sum_pair hab]
  have dy : descent F (P.partner F x).1 = (if a < b then 1 else 0) + if c < b then 1 else 0 := by
    rw [hyc, descent, hdiff b c hab.symm hbc (by rw [hF, Finset.pair_comm b c]),
      Finset.sum_singleton, Finset.sum_pair hac]
  have hsum : descent F x.1 + descent F (P.partner F x).1 = 1 ↔ (a < b ↔ a < c) := by
    rw [dx, dy]
    rcases hbc.lt_or_gt with h | h <;> by_cases h₁ : a < b <;> by_cases h₂ : a < c <;>
      simp [h, h.not_gt, h₁, h₂] <;> decide
  have hmin : ∀ d, a ≠ d → ((∀ u ∈ ({a, d} : Finset V), a ≤ u) ↔ a < d) := fun d hd =>
    ⟨fun h => (h d (by simp)).lt_of_ne hd, fun h u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      exacts [le_rfl, h.le]⟩
  have hpne : (P.partner F z).2 ≠ (P.partner F x).2 := fun e => by
    have h := hz.partner_inj hx (Prod.ext hp e)
    split_ifs at hzx2 <;> simp [h] at hzx2
  refine ⟨hp, ?_⟩
  simp only [hxb, hmin b hab] at hzx2
  simp only [hyc, hmin c hac]
  by_cases hb : a < b
  · rw [if_pos hb] at hzx2
    have h := (hlt z x hz hx hz1 rfl hp rfl hzx2).trans hsum
    split_ifs with hc
    · exact h.2 (iff_of_true hb hc)
    · exact hpne.lt_or_gt.resolve_left fun e => hc ((h.1 e).1 hb)
  · rw [if_neg hb] at hzx2
    have h := (hlt x z hx hz rfl hz1 rfl hp hzx2).trans hsum
    split_ifs with hc
    · exact hpne.lt_or_gt.resolve_right fun e => hb ((h.1 e).2 hc)
    · exact h.2 (iff_of_false hb hc)

open Classical in
/-- An acyclic pattern with its boundary points in a corridor and oddly many on a set of boundary
edges contains an acyclic pattern with one point on each edge of the corridor and none on the other
boundary edges. -/
theorem exists_rim_once (hK : K.IsPseudoManifold) {E : Finset (Finset V)} {l : Finset V → V}
    (hE : IsCorridor K E l) (hP : P.IsAcyclic)
    (hsupp : ∀ x ∈ P.pts, K.IsBoundaryEdge x.1 → x.1 ∈ E) {μ : Finset (Finset V)}
    (hμ : ∀ e ∈ μ, K.IsBoundaryEdge e) (hodd : (P.countOn μ : ZMod 2) = 1) :
    ∃ Q : K.Pattern, Q.IsAcyclic ∧ (∀ e ∈ E, Q.count e = 1) ∧
      ∀ e, K.IsBoundaryEdge e → e ∉ E → Q.count e = 0 := by
  obtain ⟨R, hR, hRa, -, -, hRc⟩ := exists_isReduced hK hP
  -- the reduced pattern keeps to the corridor and still has a point there
  have hsR : ∀ x ∈ R.pts, K.IsBoundaryEdge x.1 → x.1 ∈ E := by
    intro x hx hxb
    by_contra hxE
    obtain ⟨k, hk⟩ := hRc {x.1}
    simp only [countOn_eq_sum_count, Finset.sum_singleton] at hk
    have h0 : P.count x.1 = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2
      fun y hy e => hxE (e ▸ hsupp y hy (e.symm ▸ hxb)))
    have : 0 < R.count x.1 := Finset.card_pos.2
      (show {y ∈ R.pts | y.1 = x.1}.Nonempty from ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩)
    omega
  obtain ⟨x₀, hx₀⟩ : ∃ x ∈ R.pts, x.1 ∈ μ := by
    obtain ⟨k, hk⟩ := hRc μ
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (n := R.countOn μ) fun e => by
      rw [← hk, e, zero_add, Nat.cast_mul, ZMod.natCast_self, zero_mul] at hodd
      exact zero_ne_one hodd)
    exact ⟨x, Finset.mem_filter.1 hx⟩
  have hx₀E : x₀.1 ∈ E := hsR x₀ hx₀.1 (hμ _ hx₀.2)
  -- an arc on the boundary joins two different edges of the corridor
  have harc : ∀ F x, R.IsIncidence F x → K.IsBoundaryTriangle F →
      x.1 ∈ E ∧ (R.partner F x).1 ∈ E ∧ (R.partner F x).1 ≠ x.1 := fun F x hi hb =>
    ⟨hsR x hi.2.1 ⟨F, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩, hb⟩,
      hsR _ hi.partner.2.1 ⟨F, Finset.mem_filter.2 ⟨hi.1, hi.partner.2.2⟩, hb⟩,
      hR.partner_fst_ne hi⟩
  have hcard : ∀ x ∈ R.pts, x.1 ∈ E → ∀ F, K.IsBoundaryTriangle F → x.1 ⊆ F → R.IsIncidence F x :=
    fun x hx _ F hb h => ⟨hb.1, hx, h⟩
  -- the points nearest to the left
  let first (x : Finset V × ℤ) : Prop :=
    x ∈ R.pts ∧ x.1 ∈ E ∧ ∀ z ∈ R.pts, ¬ IsNearer (l x.1) z x
  have hfirst : ∀ F x, R.IsIncidence F x → K.IsBoundaryTriangle F → first x →
      first (R.partner F x) := by
    rintro F x hi hb ⟨-, hxE, hmin⟩
    obtain ⟨-, hyE, hne⟩ := harc F x hi hb
    refine ⟨hi.partner.2.1, hyE, fun z' hz' hnear => ?_⟩
    have hiz' : R.IsIncidence F z' := ⟨hb.1, hz', hnear.1 ▸ hi.partner.2.2⟩
    obtain ⟨-, hzE, hzne⟩ := harc F z' hiz' hb
    have hzx : (R.partner F z').1 = x.1 := hE.other_unique F hb _ hyE hi.partner.2.2 x.1 hxE
      hi.2.2 hne.symm _ hzE hiz'.partner.2.2 (hnear.1 ▸ hzne)
    obtain ⟨a, ha, ha'⟩ : ∃ a ∈ x.1, a ∈ (R.partner F x).1 := by
      by_contra hno
      push Not at hno
      have h := Finset.card_le_card (Finset.union_subset hi.2.2 hi.partner.2.2)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 hno), hE.card_eq_two _ hxE,
        hE.card_eq_two _ hyE, card_of_mem_triangles hb.1] at h
      omega
    have hl := hE.left_agree F hb _ hxE hi.2.2 _ hyE hi.partner.2.2 hne a ha ha'
    -- at either end the order is kept by the two arcs
    by_cases hla : l x.1 = a
    · have h := isNearer_partner hR hi.partner hiz' ha' (by rw [hi.partner_partner]; exact ha)
        (by rw [hi.partner_partner]; exact hzx)
        (hl.1 hla ▸ hnear)
      rw [hi.partner_partner] at h
      exact hmin _ hiz'.partner.2.1 (hla.symm ▸ h)
    · have pair : ∀ e ∈ E, a ∈ e → l e ≠ a → e = {a, l e} := fun e he hae hne' =>
        (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hae, hE.left_mem e he])
          (by rw [hE.card_eq_two e he, Finset.card_pair hne'.symm])).symm
      have hly : l (R.partner F x).1 ≠ a := fun e => hla (hl.2 e)
      have h1 := ((isNearer_other hly.symm (pair _ hyE ha' hly)).1 hnear).2
      have h := isNearer_partner hR hiz' hi.partner (hnear.1 ▸ ha') (hzx ▸ ha)
        (by rw [hi.partner_partner, hzx]) h1
      rw [hi.partner_partner] at h
      exact hmin _ hiz'.partner.2.1
        ((isNearer_other (Ne.symm hla) (pair _ hxE ha hla)).2 ⟨hzx, h⟩)
  -- they form a rim, which bounds a part
  let c : Finset V → Finset V × ℤ → ZMod 2 := fun F x =>
    if R.IsIncidence F x ∧ K.IsBoundaryTriangle F ∧ first x then 1 else 0
  have hc : c ∈ R.cycles := by
    refine ⟨⟨fun F x h => if_neg (by tauto), fun F x hi => if_congr ?_ rfl rfl⟩,
      LinearMap.mem_ker.2 (funext fun x => ?_)⟩
    · exact ⟨fun ⟨_, hb, hf⟩ => ⟨hi, hb, hi.partner_partner ▸ hfirst F _ hi.partner hb hf⟩,
        fun ⟨_, hb, hf⟩ => ⟨hi.partner, hb, hfirst F x hi hb hf⟩⟩
    · simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      by_cases hx : first x
      · rw [Finset.sum_congr rfl fun F hF => if_congr
          (show (R.IsIncidence F x ∧ K.IsBoundaryTriangle F ∧ first x) ↔ K.IsBoundaryTriangle F
            from ⟨fun h => h.2.1, fun h => ⟨isIncidence_of_mem_trianglesAt hx.1 hF, h, hx⟩⟩)
            rfl rfl, Finset.sum_boole]
        exact hK.even_boundary_trianglesAt (R.card_fst hx.1)
      · exact Finset.sum_eq_zero fun F _ => if_neg fun h => hx h.2.2
  obtain ⟨X, hX, hXc⟩ := Pattern.exists_region hRa hc
  let f : Finset V × ℤ → ZMod 2 := fun x =>
    if hx : (K.tetsAt x.1).Nonempty then X hx.choose x else 0
  have hf : ∀ s ∈ K.tets, ∀ x ∈ R.ptsIn s, X s x = f x := by
    intro s hs x hx
    obtain ⟨hxp, hxs⟩ := Finset.mem_filter.1 hx
    have hne : (K.tetsAt x.1).Nonempty := ⟨s, Finset.mem_filter.2 ⟨hs, hxs⟩⟩
    simp only [f, dif_pos hne]
    refine hK.star_connected x.1 (R.mem_edges x hxp) (X · x) (fun F hF u hu w hw => ?_) s
      (Finset.mem_filter.2 ⟨hs, hxs⟩) _ hne.choose_spec
    have hi := isIncidence_of_mem_trianglesAt hxp hF
    rcases eq_or_ne u w with rfl | huw
    · rfl
    have hpair : ({u, w} : Finset (Finset V)) ⊆ K.tetsAt F := by
      simp [Finset.insert_subset_iff, hu, hw]
    have hnb : ¬ K.IsBoundaryTriangle F := fun hb => by
      have := Finset.card_le_card hpair
      rw [Finset.card_pair huw, hb.2] at this
      omega
    have h0 := congrFun (congrFun hXc F) x
    rw [frontier_apply hi, show c F x = 0 from if_neg fun h => hnb h.2.1,
      ← Finset.eq_of_subset_of_card_le hpair
      (by rw [hK.card_tetsAt_eq hi.1 hnb, Finset.card_pair huw]), Finset.sum_pair huw] at h0
    exact CharTwo.add_eq_zero.1 h0
  have hfarc : ∀ F x, R.IsIncidence F x → f (R.partner F x) = f x := by
    intro F x hi
    obtain ⟨u, hu⟩ := tetsAt_nonempty hi.1
    obtain ⟨hu, hFu⟩ := Finset.mem_filter.1 hu
    rw [← hf u hu _ (Finset.mem_filter.2 ⟨hi.partner.2.1, hi.partner.2.2.trans hFu⟩),
      ← hf u hu x (Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFu⟩), hX.2 u F x hu hi hFu]
  have hrim : ∀ x ∈ R.pts, K.IsBoundaryEdge x.1 → (f x = 1 ↔ first x) := by
    rintro x hx ⟨F, hF, hFb⟩
    have hi := isIncidence_of_mem_trianglesAt hx hF
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hFb.2
    have hs' := Finset.mem_filter.1 (show s ∈ K.tetsAt F by simp [hs])
    have h := congrFun (congrFun hXc F) x
    rw [frontier_apply hi, hs, Finset.sum_singleton, hf s hs'.1 x
      (Finset.mem_filter.2 ⟨hx, hi.2.2.trans hs'.2⟩)] at h
    simp [h, c, hi, hFb]
  let S := {x ∈ R.pts | f x = 1}
  have hcl : ∀ F x, R.IsIncidence F x → x ∈ S → R.partner F x ∈ S := fun F x hi hx =>
    Finset.mem_filter.2 ⟨hi.partner.2.1, (hfarc F x hi).trans (Finset.mem_filter.1 hx).2⟩
  refine ⟨R.ofClosed S (Finset.filter_subset _ _) hcl, hRa.ofClosed, fun e he => ?_,
    fun e heb heE => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx hxe => ?_)⟩
  · -- every edge of the corridor has points, hence one that is first
    have hpts : ∃ x ∈ R.pts, x.1 = e := by
      have h := hE.connected (fun e => decide (∃ x ∈ R.pts, x.1 = e))
        (fun F hb e₁ h₁ h₁F e₂ h₂ h₂F => ?_) x₀.1 hx₀E e he
      · exact (decide_eq_decide.1 h).1 ⟨x₀, hx₀.1, rfl⟩
      rcases eq_or_ne e₂ e₁ with rfl | hne
      · rfl
      have step : ∀ u ∈ E, u ⊆ F → ∀ v ∈ E, v ⊆ F → v ≠ u → (∃ x ∈ R.pts, x.1 = u) →
          ∃ x ∈ R.pts, x.1 = v := by
        rintro u hu huF v hv hvF huv ⟨x, hx, rfl⟩
        have hi := hcard x hx hu F hb huF
        obtain ⟨-, hyE, hyne⟩ := harc F x hi hb
        exact ⟨_, hi.partner.2.1, hE.other_unique F hb _ hu huF v hv hvF huv _ hyE
          hi.partner.2.2 hyne⟩
      simp only [decide_eq_decide]
      exact ⟨step e₁ h₁ h₁F e₂ h₂ h₂F hne, step e₂ h₂ h₂F e₁ h₁ h₁F hne.symm⟩
    have hb := hE.isBoundaryEdge e he
    have hex : ∃ x ∈ R.pts, x.1 = e ∧ ∀ z ∈ R.pts, ¬ IsNearer (l e) z x := by
      by_cases hmin : ∀ c ∈ e, l e ≤ c
      · obtain ⟨x, hx, hx'⟩ := Finset.exists_min_image {x ∈ R.pts | x.1 = e} (·.2)
          (let ⟨x, h, h'⟩ := hpts; ⟨x, Finset.mem_filter.2 ⟨h, h'⟩⟩)
        obtain ⟨hxp, rfl⟩ := Finset.mem_filter.1 hx
        exact ⟨x, hxp, rfl, fun z hz ⟨hze, h⟩ => (hx' z (Finset.mem_filter.2 ⟨hz, hze⟩)).not_gt
          (by rwa [if_pos hmin] at h)⟩
      · obtain ⟨x, hx, hx'⟩ := Finset.exists_max_image {x ∈ R.pts | x.1 = e} (·.2)
          (let ⟨x, h, h'⟩ := hpts; ⟨x, Finset.mem_filter.2 ⟨h, h'⟩⟩)
        obtain ⟨hxp, rfl⟩ := Finset.mem_filter.1 hx
        exact ⟨x, hxp, rfl, fun z hz ⟨hze, h⟩ => (hx' z (Finset.mem_filter.2 ⟨hz, hze⟩)).not_gt
          (by rwa [if_neg hmin] at h)⟩
    obtain ⟨x, hx, rfl, hxmin⟩ := hex
    refine Finset.card_eq_one.2 ⟨x, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hx, (hrim x hx hb).2 ⟨hx, he, hxmin⟩⟩, rfl⟩,
        fun y hy => ?_⟩⟩
    obtain ⟨hyS, hye⟩ := Finset.mem_filter.1 hy
    obtain ⟨hy, hfy⟩ := Finset.mem_filter.1 hyS
    obtain ⟨-, -, hymin⟩ := (hrim y hy (hye.symm ▸ hb)).1 hfy
    by_contra hne
    have hv : y.2 ≠ x.2 := fun e => hne (Prod.ext hye e)
    rcases hv.lt_or_gt with h | h <;> by_cases hm : ∀ c ∈ x.1, l x.1 ≤ c
    · exact hxmin y hy ⟨hye, by rw [if_pos hm]; exact h⟩
    · exact hymin x hx ⟨hye.symm, by rw [hye, if_neg hm]; exact h⟩
    · exact hymin x hx ⟨hye.symm, by rw [hye, if_pos hm]; exact h⟩
    · exact hxmin y hy ⟨hye, by rw [if_neg hm]; exact h⟩
  · obtain ⟨hx, hfx⟩ := Finset.mem_filter.1 hx
    exact heE (hxe ▸ ((hrim x hx (hxe.symm ▸ heb)).1 hfx).2.1)

end LowDimensionalTopology

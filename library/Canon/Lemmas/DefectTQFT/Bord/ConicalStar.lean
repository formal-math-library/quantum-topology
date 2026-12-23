/-
Homeomorphisms of labelled complexes become cones near a vertex.
-/
import Canon.Lemmas.DefectTQFT.Bord.StarEmbedding

/-!
# Homeomorphisms become cones near a vertex

A homeomorphism of labelled complexes that takes a vertex to a vertex becomes a cone near this
vertex when what is left between two cones on the link is a product.

## Main results

* `DefectTQFT.StratifiedComplex.exists_homeomorph_isConicalAt`
-/

open Set Function DecompositionSpace EndProduct Topology Filter
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {v v' w : ℕ}

/-- A map that is a cone near a point keeps the heights near it. -/
theorem IsConicalNear.eventually_eq {g : P.Space ≃ₜ Q.Space}
    {φ : (P.link v).Space → (Q.link v').Space} {z : (P.link v).Space} {t : I}
    (h : IsConicalNear g v v' φ z t) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    ∀ᶠ y in 𝓝 (rayPoint (φ z) t), (g.symm y).1 v = y.1 v' := by
  have h2 : ∀ᶠ x in 𝓝 (rayPoint z t), x.1 v = (g x).1 v' := by
    rw [← map_rayPoint_nhds h0 h1, eventually_map]
    filter_upwards [h] with q hq
    rw [hq, rayPoint_apply_self, rayPoint_apply_self]
  rw [← h.self_of_nhds]
  have := g.symm.continuous.tendsto (g (rayPoint z t))
  rw [g.symm_apply_apply] at this
  filter_upwards [this.eventually h2] with y hy
  rw [hy, g.apply_symm_apply]

/-- A homeomorphism that takes a vertex to a vertex, and a cone near this vertex into a cone,
becomes a cone near the vertex when what is left between the two cones is a product. -/
theorem exists_homeomorph_isConicalAt (g : P.Space ≃ₜ Q.Space)
    (hl : ∀ x, Q.labelAt (g x) = P.labelAt x) {x₀ : P.Space}
    (hx₀ : x₀.1 = Pi.single v 1) (hgx₀ : (g x₀).1 = Pi.single v' 1) {a b R : I} (ha : 0 < a)
    (hab : a < b) (haR : a < R) (hR1 : R < 1)
    (hg : ∀ x : P.Space, 1 - (b : ℝ) < x.1 v → 1 - (R : ℝ) < (g x).1 v')
    {B : Set (P.link v).Space} {φ₀ : (P.link v).Space → (Q.link v').Space}
    (hB : ∀ z ∈ B, (∀ t, g (rayPoint z t) = rayPoint (φ₀ z) t) ∧ IsConicalNear g v v' φ₀ z a)
    (hE : ∀ k : (P.link v).Space × Ioo (0 : ℝ) 2 → (Q.link v').Space × Ioc (0 : ℝ) 1,
      IsOpenEmbedding k → IsEndEmbedding (k ∘ inclusion) →
      (∀ q, (Q.link v').labelAt (k q).1 = (P.link v).labelAt q.1) → ∀ r ∈ Ioo (0 : ℝ) 1,
      (∀ x ∈ φ₀ '' B, ∀ᶠ y in 𝓝 x, ∀ t : Ioc (0 : ℝ) 1,
        (y, t) ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < r) →
      ∃ Φ : (Q.link v').Space × I → (Q.link v').Space × Ioc (0 : ℝ) 1,
        IsProductAbove (k ∘ inclusion) univ Φ ∧
        (∀ q, (Q.link v').labelAt (Φ q).1 = (Q.link v').labelAt q.1) ∧
        ∀ x ∈ φ₀ '' B, ∀ᶠ y in 𝓝 x, ∀ t,
          (Φ (y, t)).1 = y ∧ ((Φ (y, t)).2 : ℝ) = r + (1 - r) * t) :
    ∃ (T : Q.Space ≃ₜ Q.Space) (φ : (P.link v).Space ≃ₜ (Q.link v').Space),
      (∀ y : Q.Space, y.1 v' ≤ 1 - (R : ℝ) → T y = y) ∧ (∀ y, Q.labelAt (T y) = Q.labelAt y) ∧
      (∀ z, (Q.link v').labelAt (φ z) = (P.link v).labelAt z) ∧
      IsConicalAt (fun x => T (g x)) v v' a φ ∧ (∀ z ∈ B, ∀ᶠ z' in 𝓝 z, φ z' = φ₀ z') ∧
      ∀ z ∈ B, ∀ t, a ≤ t → ∀ᶠ q in 𝓝 (φ₀ z, t), T (rayPoint q.1 q.2) = rayPoint q.1 q.2 := by
  obtain ⟨f, hf, hf0, hf1, hf2⟩ := exists_radius ha hab
  obtain ⟨k, hk, hj, hkl, hk1, hkr'⟩ := exists_isEndEmbedding hx₀ hgx₀ hf hf0 hf1 hf2
    (ha.trans haR) hR1
    (g.isOpenEmbedding.comp (isOpen_lt continuous_const ((continuous_apply v).comp
      continuous_subtype_val)).isOpenEmbedding_subtypeVal) (fun x _ => hl x) hg
  have hkr : ∀ x t, (x, t) ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔
      1 - (a : ℝ) < (g.symm (rayPoint x (R * radius t))).1 v := fun x t => by
    refine (hkr' x t).trans ⟨?_, fun h => ⟨_, h, g.apply_symm_apply _⟩⟩
    rintro ⟨y, hy, h⟩
    rwa [← h, g.symm_apply_apply]
  have ha' : (0 : ℝ) < a := ha
  have haR' : (a : ℝ) < R := haR
  have hR' : (0 : ℝ) < R := ha'.trans haR'
  have hR1' : (R : ℝ) < 1 := hR1
  have ha0 : a ≠ 0 := ha.ne'
  have ha1 : a ≠ 1 := (haR.trans hR1).ne
  have hray : Continuous fun q : (Q.link v').Space × I => rayPoint q.1 q.2 := continuous_rayPoint
  obtain ⟨Φ, hΦ, hΦl, hΦB⟩ := hE k hk hj hkl (a / R)
    ⟨by positivity, (div_lt_one hR').2 haR'⟩ (by
      rintro _ ⟨z, hz, rfl⟩
      have key : ∀ s ∈ (univ : Set I), ∀ᶠ q : (Q.link v').Space × I in 𝓝 (φ₀ z, s),
          (1 - (a : ℝ) < (g.symm (rayPoint q.1 q.2)).1 v ↔ q.2 < a) := fun s _ => by
        have hc : Continuous fun q : (Q.link v').Space × I => (g.symm (rayPoint q.1 q.2)).1 v :=
          (continuous_apply v).comp (continuous_subtype_val.comp (g.symm.continuous.comp hray))
        have hv : (g.symm (rayPoint (φ₀ z) s)).1 v = 1 - s := by
          rw [← (hB z hz).1, g.symm_apply_apply, rayPoint_apply_self]
        rcases lt_trichotomy s a with h | rfl | h
        · have h' : (s : ℝ) < a := h
          filter_upwards [hc.continuousAt.eventually_const_lt (u := 1 - (a : ℝ)) (by
            show _ < (g.symm (rayPoint (φ₀ z) s)).1 v
            rw [hv]
            linarith), continuous_snd.continuousAt.eventually_lt_const h] with q h1 h2
          exact iff_of_true h1 h2
        · filter_upwards [(hray.tendsto (φ₀ z, s)).eventually
            ((hB z hz).2.eventually_eq ha0 ha1)] with q hq
          rw [hq, rayPoint_apply_self, sub_lt_sub_iff_left]
          exact Iff.rfl
        · have h' : (a : ℝ) < s := h
          filter_upwards [hc.continuousAt.eventually_lt_const (u := 1 - (a : ℝ)) (by
            show (g.symm (rayPoint (φ₀ z) s)).1 v < _
            rw [hv]
            linarith), continuous_snd.continuousAt.eventually_const_lt h] with q h1 h2
          exact iff_of_false h1.not_gt h2.not_gt
      filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun y s => 1 - (a : ℝ) < (g.symm (rayPoint y s)).1 v ↔ s < a) key] with y hy t
      rw [hkr, hy _ trivial, lt_div_iff₀ hR', mul_comm]
      exact Iff.rfl)
  obtain ⟨θ, hθ⟩ := hΦ.exists_homeomorph hj
  have hΦc : Continuous Φ := by simpa using hΦ.continuousOn
  have hΦi : Injective Φ := by simpa [injOn_univ] using hΦ.injOn
  have hΦr : ∀ p, p ∉ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔ ∃ q, Φ q = p := fun p => by
    have h := hΦ.image_eq
    rw [univ_prod_univ, image_univ, univ_prod_univ] at h
    rw [← mem_range, h]
    exact ⟨fun h' => ⟨trivial, h'⟩, fun h' => h'.2⟩
  let C := {y : Q.Space // y.1 v' ≤ 1 - (R : ℝ) ∨ y.1 v' = 1}
  have hv' : Continuous fun y : Q.Space => y.1 v' :=
    (continuous_apply v').comp continuous_subtype_val
  have hC : IsClosed {y : Q.Space | y.1 v' ≤ 1 - (R : ℝ) ∨ y.1 v' = 1} :=
    (isClosed_le hv' continuous_const).union (isClosed_eq hv' continuous_const)
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  -- the heights between the two cones
  let δ : I → I := fun s => ⟨a + (R - a) * s, by have := s.2.1; nlinarith, by
    have := s.2.2
    nlinarith⟩
  have hδ : Continuous δ := Continuous.subtype_mk (by fun_prop) _
  let K := ((P.link v).Space × I) ⊕ (((Q.link v').Space × I) ⊕ C)
  let p : K → Q.Space := Sum.elim (fun q => g (rayPoint q.1 (a * q.2)))
    (Sum.elim (fun q => rayPoint (Φ q).1 (R * radius (Φ q).2)) Subtype.val)
  let q : K → Q.Space := Sum.elim (fun q => rayPoint (θ.symm q.1) (a * q.2))
    (Sum.elim (fun q => rayPoint q.1 (δ q.2)) Subtype.val)
  have hrad : Continuous radius := Continuous.subtype_mk continuous_subtype_val _
  have hp : Continuous p := by
    have h1 : Continuous fun q : (P.link v).Space × I => g (rayPoint q.1 (a * q.2)) :=
      g.continuous.comp (continuous_rayPoint.comp
        (continuous_fst.prodMk (continuous_const.mul continuous_snd)))
    have h2 : Continuous fun q : (Q.link v').Space × I => rayPoint (Φ q).1 (R * radius (Φ q).2) :=
      hray.comp (hΦc.fst.prodMk (continuous_const.mul (hrad.comp hΦc.snd)))
    exact h1.sumElim (h2.sumElim continuous_subtype_val)
  have hq : Continuous q := by
    have h1 : Continuous fun q : (P.link v).Space × I => rayPoint (θ.symm q.1) (a * q.2) :=
      hray.comp ((θ.symm.continuous.comp continuous_fst).prodMk
        (continuous_const.mul continuous_snd))
    have h2 : Continuous fun q : (Q.link v').Space × I => rayPoint q.1 (δ q.2) :=
      hray.comp (continuous_fst.prodMk (hδ.comp continuous_snd))
    exact h1.sumElim (h2.sumElim continuous_subtype_val)
  have hδa : ∀ s, (a : ℝ) ≤ δ s := fun s =>
    le_add_of_nonneg_right (mul_nonneg (by linarith) s.2.1)
  have hinl : ∀ z t, 1 - (R : ℝ) < (g (rayPoint z (a * t))).1 v' := fun z t => hg _ (by
    have := t.2.2
    have hab' : (a : ℝ) < b := hab
    rw [rayPoint_apply_self, Icc.coe_mul]
    nlinarith)
  have hmul : ∀ t : I, (a * t = 0 ↔ t = 0) := fun t =>
    ⟨fun h => (mul_eq_zero.1 h).resolve_left ha0, fun h => by rw [h, mul_zero]⟩
  have hk1' : ∀ z, g (rayPoint z a) = rayPoint (k (inclusion (z, ⟨1, one_pos, le_rfl⟩))).1
      (R * radius (k (inclusion (z, ⟨1, one_pos, le_rfl⟩))).2) := fun z =>
    hk1 (inclusion (z, ⟨1, one_pos, le_rfl⟩)) a hf1.symm
  -- the inner cone meets the product in the bottom
  have h₁ : ∀ z t x s, p (.inl (z, t)) = p (.inr (.inl (x, s))) ↔ t = 1 ∧ s = 0 ∧ θ x = z := by
    intro z t x s
    constructor
    · intro h
      replace h : g (rayPoint z (a * t)) = rayPoint (Φ (x, s)).1 (R * radius (Φ (x, s)).2) := h
      have ht : t = 1 := by
        have h2 := mt (hkr (Φ (x, s)).1 (Φ (x, s)).2).2 ((hΦr _).2 ⟨_, rfl⟩)
        rw [← h, g.symm_apply_apply, rayPoint_apply_self, Icc.coe_mul] at h2
        refine Subtype.ext (le_antisymm t.2.2 (le_of_mul_le_mul_left ?_ ha'))
        show (a : ℝ) * 1 ≤ a * t
        linarith
      rw [ht, mul_one, hk1', rayPoint_eq_iff] at h
      have h2 : (k ∘ inclusion) (z, ⟨1, one_pos, le_rfl⟩) = Φ (x, s) := by
        have h3 : ((k (inclusion (z, ⟨1, one_pos, le_rfl⟩))).2 : ℝ) = (Φ (x, s)).2 :=
          mul_left_cancel₀ hR'.ne' (congrArg Subtype.val h.1)
        refine Prod.ext (h.2.resolve_left fun h0 => ?_) (Subtype.ext h3)
        exact (mul_pos hR' (k (inclusion (z, ⟨1, one_pos, le_rfl⟩))).2.2.1).ne'
          (congrArg Subtype.val h0)
      obtain ⟨⟨x', s'⟩, ⟨-, hs'⟩, e⟩ := hΦ.image_zero.ge ⟨by simp, _, rfl, h2⟩
      obtain rfl : s' = 0 := hs'
      obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 (hΦi e)
      refine ⟨ht, rfl, ?_⟩
      exact congrArg Prod.fst (hj.isClosedEmbedding.injective ((hθ _).symm.trans h2.symm))
    · rintro ⟨rfl, rfl, rfl⟩
      show g (rayPoint (θ x) (a * 1)) = rayPoint (Φ (x, 0)).1 (R * radius (Φ (x, 0)).2)
      rw [mul_one, hθ]
      exact hk1' _
  have h₁' : ∀ z t x s, q (.inl (z, t)) = q (.inr (.inl (x, s))) ↔ t = 1 ∧ s = 0 ∧ θ x = z := by
    intro z t x s
    show rayPoint (θ.symm z) (a * t) = rayPoint x (δ s) ↔ _
    rw [rayPoint_eq_iff]
    constructor
    · rintro ⟨h, h'⟩
      have h2 : (a : ℝ) * t = a + (R - a) * s := congrArg Subtype.val h
      have ht : (t : ℝ) = 1 := le_antisymm t.2.2 (le_of_mul_le_mul_left (by
        nlinarith [s.2.1]) ha')
      have hs : (s : ℝ) = 0 := by
        rw [ht, mul_one] at h2
        exact (mul_eq_zero.1 (by linarith)).resolve_left (sub_pos.2 haR').ne'
      obtain rfl : t = 1 := Subtype.ext ht
      refine ⟨rfl, Subtype.ext hs, ?_⟩
      rw [← h'.resolve_left fun h0 => ha0 (by rwa [mul_one] at h0), θ.apply_symm_apply]
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨Subtype.ext ?_, .inr (θ.symm_apply_apply x)⟩
      show (a : ℝ) * 1 = a + (R - a) * 0
      ring
  -- it meets the rest in the vertex
  have hx₀' : ∀ z, rayPoint z 0 = x₀ := fun z => Subtype.ext ((ray_zero v _).trans hx₀.symm)
  have hy₀' : ∀ z, rayPoint z 0 = g x₀ := fun z => Subtype.ext ((ray_zero v' _).trans hgx₀.symm)
  have h₂ : ∀ z t (y : C), p (.inl (z, t)) = y.1 ↔ t = 0 ∧ y.1 = g x₀ := fun z t y => by
    constructor
    · intro h
      have h1 : y.1 = g x₀ := Subtype.ext ((val_eq_single_of_apply_eq_one
        (y.2.resolve_left fun h' => (hinl z t).not_ge (by
          rw [← h] at h'
          exact h'))).trans hgx₀.symm)
      have h2 := congrArg (fun x : P.Space => x.1 v) (g.injective (h.trans h1))
      simp only [rayPoint_apply_self, hx₀, Pi.single_eq_same, sub_eq_self] at h2
      exact ⟨(hmul t).1 (Subtype.ext h2), h1⟩
    · rintro ⟨rfl, h⟩
      show g (rayPoint z (a * 0)) = y.1
      rw [mul_zero, hx₀', h]
  have h₂' : ∀ z t (y : C), q (.inl (z, t)) = y.1 ↔ t = 0 ∧ y.1 = g x₀ := fun z t y => by
    have h0 : (q (.inl (z, t))).1 v' = 1 - a * t := rayPoint_apply_self _ _
    constructor
    · intro h
      have h1 : y.1.1 v' = 1 := y.2.resolve_left fun h' => by
        rw [← h, h0] at h'
        nlinarith [t.2.2]
      have h2 : y.1 = g x₀ := Subtype.ext ((val_eq_single_of_apply_eq_one h1).trans hgx₀.symm)
      refine ⟨(hmul t).1 (Subtype.ext ?_), h2⟩
      rw [← h, h0] at h1
      show (a : ℝ) * t = 0
      linarith
    · rintro ⟨rfl, h⟩
      show rayPoint (θ.symm z) (a * 0) = y.1
      rw [mul_zero, hy₀', h]
  -- the product meets the rest in the top
  have h₃ : ∀ x s (y : C), p (.inr (.inl (x, s))) = y.1 ↔ s = 1 ∧ rayPoint x R = y.1 :=
      fun x s y => by
    have h1 : ∀ x, p (.inr (.inl (x, 1))) = rayPoint x R := fun x => by
      show rayPoint (Φ (x, 1)).1 (R * radius (Φ (x, 1)).2) = _
      rw [hΦ.apply_one x trivial]
      exact congrArg (rayPoint x) (mul_one R)
    have h0 : (p (.inr (.inl (x, s)))).1 v' = 1 - R * (Φ (x, s)).2 := rayPoint_apply_self _ _
    constructor
    · intro h
      have h2 : ((Φ (x, s)).2 : ℝ) = 1 := le_antisymm (Φ (x, s)).2.2.2 (by
        have h3 := (Φ (x, s)).2.2.1
        rcases y.2 with h' | h'
        · rw [← h, h0] at h'
          exact le_of_mul_le_mul_left (by linarith) hR'
        · rw [← h, h0] at h'
          nlinarith)
      obtain ⟨-, rfl⟩ := Prod.mk_inj.1 (hΦi ((hΦ.apply_one (Φ (x, s)).1 trivial).trans
        (Prod.ext rfl (Subtype.ext h2.symm))))
      exact ⟨rfl, (h1 x).symm.trans h⟩
    · rintro ⟨rfl, h⟩
      exact (h1 x).trans h
  have h₃' : ∀ x s (y : C), q (.inr (.inl (x, s))) = y.1 ↔ s = 1 ∧ rayPoint x R = y.1 :=
      fun x s y => by
    have h1 : δ 1 = R := Subtype.ext (by
      show (a : ℝ) + (R - a) * 1 = R
      ring)
    have h0 : (q (.inr (.inl (x, s)))).1 v' = 1 - (a + (R - a) * s) := rayPoint_apply_self _ _
    constructor
    · intro h
      have h2 : (s : ℝ) = 1 := le_antisymm s.2.2 (by
        rcases y.2 with h' | h'
        · rw [← h, h0] at h'
          exact le_of_mul_le_mul_left (by linarith) (sub_pos.2 haR')
        · rw [← h, h0] at h'
          nlinarith [s.2.1])
      obtain rfl : s = 1 := Subtype.ext h2
      exact ⟨rfl, (congrArg (rayPoint x) h1).symm.trans h⟩
    · rintro ⟨rfl, h⟩
      exact (congrArg (rayPoint x) h1).trans h
  have hfib : ∀ c d, p c = p d ↔ q c = q d := by
    have hsymm : ∀ c d, (p c = p d ↔ q c = q d) → (p d = p c ↔ q d = q c) := fun c d h => by
      rw [eq_comm, h, eq_comm]
    have h12 : ∀ z t x s, p (.inl (z, t)) = p (.inr (.inl (x, s))) ↔
        q (.inl (z, t)) = q (.inr (.inl (x, s))) := fun z t x s =>
      (h₁ z t x s).trans (h₁' z t x s).symm
    have h13 : ∀ z t (y : C), p (.inl (z, t)) = p (.inr (.inr y)) ↔
        q (.inl (z, t)) = q (.inr (.inr y)) := fun z t y => (h₂ z t y).trans (h₂' z t y).symm
    have h23 : ∀ x s (y : C), p (.inr (.inl (x, s))) = p (.inr (.inr y)) ↔
        q (.inr (.inl (x, s))) = q (.inr (.inr y)) := fun x s y =>
      (h₃ x s y).trans (h₃' x s y).symm
    rintro (⟨z, t⟩ | ⟨x, s⟩ | y) (⟨z', t'⟩ | ⟨x', s'⟩ | y')
    · show g (rayPoint z (a * t)) = g (rayPoint z' (a * t')) ↔
        rayPoint (θ.symm z) (a * t) = rayPoint (θ.symm z') (a * t')
      rw [g.injective.eq_iff, rayPoint_eq_iff, rayPoint_eq_iff, θ.symm.injective.eq_iff]
    · exact h12 _ _ _ _
    · exact h13 _ _ _
    · exact hsymm _ _ (h12 _ _ _ _)
    · constructor
      · intro h
        obtain ⟨h1, h2⟩ := rayPoint_eq_iff.1 h
        have h3 : ((Φ (x, s)).2 : ℝ) = (Φ (x', s')).2 :=
          mul_left_cancel₀ hR'.ne' (congrArg Subtype.val h1)
        rw [hΦi (Prod.ext (h2.resolve_left fun h0 =>
          (mul_pos hR' (Φ (x, s)).2.2.1).ne' (congrArg Subtype.val h0)) (Subtype.ext h3))]
      · intro h
        obtain ⟨h1, h2⟩ := rayPoint_eq_iff.1 h
        have h3 : (R - a) * (s : ℝ) = (R - a) * s' := add_left_cancel (congrArg Subtype.val h1)
        obtain rfl : s = s' := Subtype.ext (mul_left_cancel₀ (sub_pos.2 haR').ne' h3)
        obtain rfl : x = x' :=
          h2.resolve_left fun h0 => (ha'.trans_le (hδa s)).ne' (congrArg Subtype.val h0)
        rfl
    · exact h23 _ _ _
    · exact hsymm _ _ (h13 _ _ _)
    · exact hsymm _ _ (h23 _ _ _)
    · exact Iff.rfl
  have hps : Surjective p := fun y => by
    by_cases hy : y.1 v' ≤ 1 - (R : ℝ) ∨ y.1 v' = 1
    · exact ⟨.inr (.inr ⟨y, hy⟩), rfl⟩
    obtain ⟨hy1, hy2⟩ := not_or.1 hy
    by_cases hu : 1 - (a : ℝ) < (g.symm y).1 v
    · rcases eq_or_ne ((g.symm y).1 v) 1 with h | h
      · refine absurd ?_ hy2
        have : g.symm y = x₀ := Subtype.ext ((val_eq_single_of_apply_eq_one h).trans hx₀.symm)
        rw [← g.apply_symm_apply y, this, hgx₀, Pi.single_eq_same]
      · obtain ⟨z, r, -, -, hr, e⟩ := exists_rayPoint_eq _ (by linarith) h
        exact ⟨.inl (z, ⟨r / a, div_nonneg r.2.1 ha'.le, (div_le_one ha').2 (by linarith)⟩),
          (congrArg (fun t => g (rayPoint z t)) (Subtype.ext (mul_div_cancel₀ _ ha'.ne'))).trans
            ((congrArg g e).trans (g.apply_symm_apply y))⟩
    · obtain ⟨x, r, hr0, -, hr, e⟩ := exists_rayPoint_eq y (by linarith) hy2
      have hr0' : (0 : ℝ) < r := lt_of_le_of_ne r.2.1 fun h => hr0 (Subtype.ext h.symm)
      let h : Ioc (0 : ℝ) 1 := ⟨r / R, by positivity, (div_le_one hR').2 (by linarith)⟩
      have hrad : R * radius h = r := Subtype.ext (mul_div_cancel₀ _ hR'.ne')
      obtain ⟨⟨x', s⟩, h2⟩ := (hΦr (x, h)).1 fun h' => hu (by rwa [hkr, hrad, e] at h')
      refine ⟨.inr (.inl (x', s)), ?_⟩
      show rayPoint (Φ (x', s)).1 (R * radius (Φ (x', s)).2) = y
      rw [h2, hrad, e]
  have hqs : Surjective q := fun y => by
    by_cases hy : y.1 v' ≤ 1 - (R : ℝ) ∨ y.1 v' = 1
    · exact ⟨.inr (.inr ⟨y, hy⟩), rfl⟩
    obtain ⟨hy1, hy2⟩ := not_or.1 hy
    obtain ⟨x, r, -, -, hr, e⟩ := exists_rayPoint_eq y (by linarith) hy2
    rcases le_total (r : ℝ) a with h | h
    · refine ⟨.inl (θ x, ⟨r / a, div_nonneg r.2.1 ha'.le, (div_le_one ha').2 h⟩), ?_⟩
      show rayPoint (θ.symm (θ x)) (a * _) = y
      rw [θ.symm_apply_apply]
      exact (congrArg (rayPoint x) (Subtype.ext (mul_div_cancel₀ _ ha'.ne'))).trans e
    · have hRa := sub_pos.2 haR'
      refine ⟨.inr (.inl (x, ⟨(r - a) / (R - a), div_nonneg (sub_nonneg.2 h) hRa.le,
        (div_le_one hRa).2 (by linarith)⟩)), (congrArg (rayPoint x) (Subtype.ext ?_)).trans e⟩
      show (a : ℝ) + (R - a) * ((r - a) / (R - a)) = r
      rw [mul_div_cancel₀ _ hRa.ne', add_sub_cancel]
  obtain ⟨T, hT⟩ := exists_homeomorph_of_fibers hp hq hps hqs hfib
  have hTC : ∀ y : Q.Space, y.1 v' ≤ 1 - (R : ℝ) → T y = y := fun y hy =>
    hT (.inr (.inr ⟨y, .inl hy⟩))
  have hTg : ∀ z t, T (g (rayPoint z (a * t))) = rayPoint (θ.symm z) (a * t) := fun z t =>
    hT (.inl (z, t))
  have hTΦ : ∀ x s, T (rayPoint (Φ (x, s)).1 (R * radius (Φ (x, s)).2)) = rayPoint x (δ s) :=
    fun x s => hT (.inr (.inl (x, s)))
  have hθl : ∀ x, (P.link v).labelAt (θ x) = (Q.link v').labelAt x := fun x => by
    rw [← hΦl (x, 0), hθ]
    exact (hkl (inclusion (θ x, ⟨1, one_pos, le_rfl⟩))).symm
  have hcon : IsConicalAt (fun x => T (g x)) v v' a θ.symm := fun z t ht => by
    have h : a * ⟨t / a, div_nonneg t.2.1 ha'.le, (div_le_one ha').2 ht⟩ = t :=
      Subtype.ext (mul_div_cancel₀ _ ha'.ne')
    rw [← h]
    exact hTg _ _
  -- near the given rays nothing moves above the inner cone
  have hup : ∀ z ∈ B, ∀ᶠ y in 𝓝 (φ₀ z), g (rayPoint (θ y) a) = rayPoint y a ∧
      ∀ s, a ≤ s → T (rayPoint y s) = rayPoint y s := fun z hz => by
    filter_upwards [hΦB _ (mem_image_of_mem φ₀ hz)] with y hy
    have h : ∀ s, rayPoint (Φ (y, s)).1 (R * radius (Φ (y, s)).2) = rayPoint y (δ s) := fun s => by
      rw [(hy s).1]
      refine congrArg (rayPoint y) (Subtype.ext ?_)
      show (R : ℝ) * (Φ (y, s)).2 = a + (R - a) * s
      rw [(hy s).2]
      field_simp
    have h0 : δ 0 = a := Subtype.ext (by
      show (a : ℝ) + (R - a) * 0 = a
      ring)
    refine ⟨?_, fun s hs => ?_⟩
    · rw [hk1', ← comp_apply (f := k), ← hθ, h, h0]
    · rcases le_or_gt R s with hs' | hs'
      · refine hTC _ ?_
        rw [rayPoint_apply_self]
        exact sub_le_sub_left (show (R : ℝ) ≤ s from hs') 1
      · have hRa := sub_pos.2 haR'
        have h1 : (a : ℝ) ≤ s := hs
        have h2 : (s : ℝ) < R := hs'
        have h3 : δ ⟨(s - a) / (R - a), div_nonneg (sub_nonneg.2 h1) hRa.le,
            (div_le_one hRa).2 (by linarith)⟩ = s := Subtype.ext (by
          show (a : ℝ) + (R - a) * ((s - a) / (R - a)) = s
          rw [mul_div_cancel₀ _ hRa.ne', add_sub_cancel])
        rw [← h3, ← h, hTΦ, h]
  have hφ : ∀ z ∈ B, θ.symm z = φ₀ z ∧ ∀ᶠ z' in 𝓝 z, θ.symm z' = φ₀ z' := fun z hz => by
    have h1 : θ.symm z = φ₀ z := by
      have h := (hup z hz).self_of_nhds.1
      rw [← (hB z hz).1, g.injective.eq_iff, rayPoint_eq_iff] at h
      exact θ.symm_apply_eq.2 (h.2.resolve_left ha0).symm
    refine ⟨h1, ?_⟩
    have h2 := θ.symm.continuous.tendsto z
    rw [h1] at h2
    filter_upwards [h2.eventually (hup z hz), ((Continuous.prodMk_left a).tendsto z).eventually
      (hB z hz).2] with z' h3 h4
    have h5 := h3.1
    rw [θ.apply_symm_apply, h4, rayPoint_eq_iff] at h5
    exact (h5.2.resolve_left ha0).symm
  refine ⟨T, θ.symm, hTC, fun y => ?_, fun z => ?_, hcon, fun z hz => (hφ z hz).2,
    fun z hz t ht => ?_⟩
  · obtain ⟨⟨z, t⟩ | ⟨x, s⟩ | y, rfl⟩ := hps y
    · show Q.labelAt (T (g (rayPoint z (a * t)))) = Q.labelAt (g (rayPoint z (a * t)))
      rw [hTg]
      rcases eq_or_ne t 0 with rfl | h0
      · rw [mul_zero, hx₀', hy₀']
      · have h0' : a * t ≠ 0 := mt (hmul t).1 h0
        have h1 : a * t ≠ 1 := fun h => by
          have : (a : ℝ) * t = 1 := congrArg Subtype.val h
          nlinarith [t.2.2]
        rw [hl, labelAt_rayPoint _ h0' h1, labelAt_rayPoint _ h0' h1, ← hθl, θ.apply_symm_apply]
    · show Q.labelAt (T (rayPoint (Φ (x, s)).1 (R * radius (Φ (x, s)).2))) =
        Q.labelAt (rayPoint (Φ (x, s)).1 (R * radius (Φ (x, s)).2))
      have h0 := mul_pos hR' (Φ (x, s)).2.2.1
      have h1 : (R : ℝ) * (Φ (x, s)).2 < 1 := by nlinarith [(Φ (x, s)).2.2.2]
      have h2 : (δ s : ℝ) < 1 := by
        show (a : ℝ) + (R - a) * s < 1
        nlinarith [s.2.2]
      rw [hTΦ, labelAt_rayPoint x (fun h => (ha'.trans_le (hδa s)).ne' (congrArg Subtype.val h))
        fun h => h2.ne (congrArg Subtype.val h), labelAt_rayPoint _
        (fun h => h0.ne' (congrArg Subtype.val h)) fun h => h1.ne (congrArg Subtype.val h), hΦl]
    · exact congrArg _ (hT (.inr (.inr y)))
  · rw [← hθl, θ.apply_symm_apply]
  · rcases ht.eq_or_lt with rfl | ht
    · have h1 := θ.continuous.tendsto (φ₀ z)
      rw [← θ.symm_apply_eq.1 (hφ z hz).1] at h1
      have h2 := h1.comp (continuous_fst.tendsto (φ₀ z, a))
      filter_upwards [(continuous_fst.tendsto (φ₀ z, a)).eventually (hup z hz),
        (h2.prodMk_nhds (continuous_snd.tendsto (φ₀ z, a))).eventually (hB z hz).2,
        h2.eventually (hφ z hz).2] with q h3 h4 h5
      rcases le_total a q.2 with h | h
      · exact h3.2 _ h
      · have h6 := hcon (θ q.1) q.2 h
        dsimp only [comp_apply] at h4 h5 h6
        rwa [h4, ← h5, θ.symm_apply_apply] at h6
    · filter_upwards [(continuous_fst.tendsto (φ₀ z, t)).eventually (hup z hz),
        (continuous_snd.tendsto (φ₀ z, t)).eventually_const_lt ht] with q h1 h2
      exact h1.2 _ h2.le

end DefectTQFT.StratifiedComplex

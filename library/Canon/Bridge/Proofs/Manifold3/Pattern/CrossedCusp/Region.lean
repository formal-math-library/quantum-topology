/-
What a cut leaves of a lifted cusp component in a piece.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.CrossedCusp.Bars
import Canon.Bridge.Proofs.Manifold3.Pattern.CrossedCusp.RimArc

/-!
# A crossed cusp in a piece

Let the rim of a cut leave the cusp part only at sides, let its arcs there miss the sides or run
between two of them, and let lifted cusp components with sides be rectangles or strips.  What a
piece has of one off the edges is connected.  If the piece has a point over rim and sides there,
the surfaces at it are bars: none can be a line, as a line would be moved along the strip across a
bar.  So that part is bounded, it has one bar or two, and with one bar it ends at the other end of a
rectangle, off the sides and the surface.

## Main results

* `Manifold3.Pattern.crossing_regions`: connected, and compact with at most two bars and two sides,
  and with an end on the edge if it has one bar.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Filter Function Topology TopManifold Canon
open scoped Pointwise

namespace Manifold3.Pattern

/-- A part beside two separate bars is not on the same hand of both. -/
private theorem false_of_same_hand {S K₁ K₂ l₁ r₁ l₂ r₂ A : Set (ℝ × ℝ)} (hl₁ : IsOpen l₁)
    (hr₁ : IsOpen r₁) (hl₂ : IsOpen l₂) (hr₂ : IsOpen r₂) (hd₁ : Disjoint l₁ r₁)
    (hd₂ : Disjoint l₂ r₂) (h₁ : l₁ ∪ r₁ = S \ K₁) (h₂ : l₂ ∪ r₂ = S \ K₂)
    (hc₁ : IsPreconnected (S ∩ K₁)) (hc₂ : IsPreconnected (S ∩ K₂)) (hne : (S ∩ K₁).Nonempty)
    (hdis : Disjoint K₁ K₂) (hrc : IsPreconnected r₁) (hKr : S ∩ K₁ ⊆ closure r₁)
    (hA₁ : A ⊆ l₁) (hA₂ : A ⊆ l₂) (hK₁ : S ∩ K₁ ⊆ closure A) (hK₂ : S ∩ K₂ ⊆ closure A)
    (hfar : (r₁ ∩ r₂).Nonempty) : False := by
  -- each bar is on that hand of the other
  have side : ∀ {K K' l r : Set (ℝ × ℝ)}, IsOpen l → IsOpen r → Disjoint l r → l ∪ r = S \ K' →
      IsPreconnected (S ∩ K) → Disjoint K K' → A ⊆ l → S ∩ K ⊆ closure A → S ∩ K ⊆ l :=
    fun {K K' l r} hl hr hd hcov hc hdK hAl hKA x hx => by
      have hsub : S ∩ K ⊆ l ∪ r := hcov.symm ▸ fun y hy =>
        ⟨hy.1, disjoint_left.1 hdK hy.2⟩
      exact (hcov.symm ▸ hsub hx : x ∈ l ∪ r).resolve_right fun hxr =>
        disjoint_left.1 (hd.symm.closure_right hr) hxr (closure_mono hAl (hKA hx))
  have h21 : S ∩ K₂ ⊆ l₁ := side hl₁ hr₁ hd₁ h₁ hc₂ hdis.symm hA₁ hK₂
  have h12 : S ∩ K₁ ⊆ l₂ := side hl₂ hr₂ hd₂ h₂ hc₁ hdis hA₂ hK₁
  -- so the other hand of the first is on that hand of the second
  have hT : IsPreconnected (r₁ ∪ S ∩ K₁) :=
    hrc.subset_closure subset_union_left (union_subset subset_closure hKr)
  have hsub : r₁ ∪ S ∩ K₁ ⊆ l₂ ∪ r₂ := by
    rw [h₂]
    rintro x (hx | hx)
    · have hxS : x ∈ S \ K₁ := h₁.le (.inr hx)
      exact ⟨hxS.1, fun hK => disjoint_left.1 hd₁ (h21 ⟨hxS.1, hK⟩) hx⟩
    · exact ⟨hx.1, disjoint_left.1 hdis hx.2⟩
  obtain ⟨x, hx₁, hx₂⟩ := hfar
  refine disjoint_left.1 hd₂ ?_ hx₂
  exact hT.subset_left_of_subset_union hl₂ hr₂ hd₂ hsub
    (hne.mono fun y hy => ⟨.inr hy, h12 hy⟩) (.inl hx₁)

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {C : TwoSidedCut X}
  (hp : IsUniversalCover p) (w₀ : W) [T2Space X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W]
  (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
  (hS : IsTopologicalManifold 2 C.surface) {K D O : Set X} (hK : IsClosed K)
  (hKb : K ⊆ boundary 3 X) (hO : IsClosed O) (hOK : boundary 3 X \ K ⊆ O)
  (hfr : C.surface ∩ K ∩ O ⊆ D) (hDO : D ⊆ O)
  (honce : ∀ u v : W, IsPreconnected
    (connectedComponentIn (p ⁻¹' C.surface) u ∩ connectedComponentIn (p ⁻¹' K) v))
  (hspan : ∀ z ∈ p ⁻¹' (C.surface ∩ K),
    Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z) (p ⁻¹' D) ∨
      ∃ a b, connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z ∩ p ⁻¹' D = {a, b} ∧
        connectedComponentIn (p ⁻¹' D) a ≠ connectedComponentIn (p ⁻¹' D) b)
  (hrim : ∀ z, p z ∈ C.surface ∩ boundary 3 X →
    connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z ⊆ p ⁻¹' K →
    ¬ IsCompact (connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z))
  {w : W}

include hp hS hK hKb hO hOK hfr hspan hrim in
omit [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- An arc of the lifted rim stays one without the sides. -/
theorem isPreconnected_arc_diff {z : W} (hz : z ∈ p ⁻¹' (C.surface ∩ K)) :
    IsPreconnected (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z \ p ⁻¹' D) := by
  rcases hspan z hz with h | h
  · rw [sdiff_eq_left.2 h]
    exact isPreconnected_connectedComponentIn
  · exact (arc_of_meets_sides hp hS hK hKb ((inter_subset_inter_right _
      (closure_minimal hOK hO)).trans hfr) hrim hz h).2.1

namespace CuspBox

variable (χ : CuspBox p (connectedComponentIn (p ⁻¹' K) w) D O)

include hS hK hKb hO hOK hfr honce hspan hrim in
omit [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- A surface that meets the sides is a bar. -/
theorem bar {z : W} (hz : z ∈ connectedComponentIn (p ⁻¹' K) w) {e : Piece (p w₀) C.surface}
    (he : z ∈ hp.pieceSet w₀ e)
    (hm : ¬ Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z) (p ⁻¹' D)) :
    IsCompact (χ.pull (hp.pieceSet w₀ e)) ∧ IsPreconnected (χ.pull (hp.pieceSet w₀ e)) ∧
      univ ×ˢ Ioo (-1) 1 ∩ χ.pull (hp.pieceSet w₀ e) ⊆ χ.inner ∧
      IsPreconnected (univ ×ˢ Ioo (-1) 1 ∩ χ.pull (hp.pieceSet w₀ e)) ∧
      (univ ×ˢ Ioo (-1) 1 ∩ χ.pull (hp.pieceSet w₀ e)).Nonempty ∧
      (∃ s ∈ χ.pull (hp.pieceSet w₀ e), s.2 = -1) ∧
      (∃ t ∈ χ.pull (hp.pieceSet w₀ e), t.2 = 1) ∧
      connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ e ⊆
        closure ((connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ e) \ p ⁻¹' D) := by
  have heq := TwoSidedCut.inter_pieceSet_eq hp w₀ honce hz he
  have hzSK : z ∈ p ⁻¹' (C.surface ∩ K) :=
    ⟨he.1, connectedComponentIn_subset (p ⁻¹' K) w hz⟩
  have hspan' := (hspan z hzSK).resolve_left hm
  obtain ⟨hcpt, hpre, hcl⟩ := arc_of_meets_sides hp hS hK hKb
    ((inter_subset_inter_right _ (closure_minimal hOK hO)).trans hfr) hrim hzSK hspan'
  set Z := connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z
  have hmid : univ ×ˢ Ioo (-1) 1 ∩ χ.pull (hp.pieceSet w₀ e) = χ.pull (Z \ p ⁻¹' D) := by
    ext x
    constructor
    · rintro ⟨hx, h, hxe⟩
      refine ⟨h, heq.le ⟨(χ.chart _).2, hxe⟩, fun hD => ?_⟩
      rcases (χ.mem_side ⟨x, h⟩).1 hD with h' | h'
      · linarith [hx.2.1, show x.2 = -1 from h']
      · linarith [hx.2.2, show x.2 = 1 from h']
    · rintro ⟨h, hxZ, hxD⟩
      have hn := mt (χ.mem_side ⟨x, h⟩).2 hxD
      rw [not_or] at hn
      exact ⟨⟨trivial, lt_of_le_of_ne h.2.1 fun e => hn.1 e.symm, lt_of_le_of_ne h.2.2 hn.2⟩, h,
        (heq.ge hxZ).2⟩
  have hsub : Z \ p ⁻¹' D ⊆ connectedComponentIn (p ⁻¹' K) w := fun y hy => (heq.ge hy.1).1
  obtain ⟨a, b, hab, hne⟩ := hspan'
  have haZ := hab.ge (mem_insert a {b})
  have hbZ := hab.ge (mem_insert_of_mem a rfl)
  obtain ⟨xa, rfl⟩ := χ.exists_eq (heq.ge haZ.1).1
  obtain ⟨xb, rfl⟩ := χ.exists_eq (heq.ge hbZ.1).1
  have hys : xa.1.2 ≠ xb.1.2 := fun h =>
    hne (connectedComponentIn_eq (χ.mem_component_side h haZ.2))
  have hends : (∃ s ∈ χ.pull (hp.pieceSet w₀ e), s.2 = -1) ∧
      ∃ t ∈ χ.pull (hp.pieceSet w₀ e), t.2 = 1 := by
    have ha := χ.mem_pull_iff.2 (heq.ge haZ.1).2
    have hb := χ.mem_pull_iff.2 (heq.ge hbZ.1).2
    rcases (χ.mem_side xa).1 haZ.2 with h | h <;> rcases (χ.mem_side xb).1 hbZ.2 with h' | h'
    · exact absurd (h.trans h'.symm) hys
    · exact ⟨⟨_, ha, h⟩, _, hb, h'⟩
    · exact ⟨⟨_, hb, h'⟩, _, ha, h⟩
    · exact absurd (h.trans h'.symm) hys
  refine ⟨χ.isCompact_pull (heq.symm ▸ hcpt),
    χ.isPreconnected_pull (heq.symm ▸ isPreconnected_connectedComponentIn), ?_, ?_, ?_, hends.1,
    hends.2, ?_⟩
  · rw [hmid]
    refine χ.pull_subset_inner (disjoint_left.2 fun y hy hyO => hy.2 ?_)
    exact hfr ⟨connectedComponentIn_subset (p ⁻¹' (C.surface ∩ K)) z hy.1, hyO⟩
  · rw [hmid]
    exact χ.isPreconnected_pull (by rwa [inter_eq_right.2 hsub])
  · rw [hmid]
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨z, hcl (mem_connectedComponentIn hzSK)⟩
    obtain ⟨x, rfl⟩ := χ.exists_eq (hsub hy)
    exact ⟨x, χ.mem_pull_iff.2 hy⟩
  · rw [heq]
    exact hcl

include hp w₀ χ hS hK hKb hO hOK hfr honce hspan hrim in
omit [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- Beside a bar no surface is a line. -/
theorem meets_sides {t : W} (ht : t ∈ connectedComponentIn (p ⁻¹' K) w) (htS : p t ∈ C.surface)
    (htD : p t ∈ D) {z : W} (hz : z ∈ connectedComponentIn (p ⁻¹' K) w) (hzS : p z ∈ C.surface) :
    ¬ Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z) (p ⁻¹' D) := by
  intro hd
  have := hp.simplyConnectedSpace
  set R := p ⁻¹' (C.surface ∩ K)
  have hzR : z ∈ R := ⟨hzS, connectedComponentIn_subset (p ⁻¹' K) w hz⟩
  have htR : t ∈ R := ⟨htS, connectedComponentIn_subset (p ⁻¹' K) w ht⟩
  have hfr' := (inter_subset_inter_right _ (closure_minimal hOK hO)).trans hfr
  have hline := rim_component_eq hp hS hK hKb hfr' hzR hd
  have hzb : p z ∈ C.surface ∩ boundary 3 X := ⟨hzS, hKb hzR.2⟩
  have hnc := hrim z hzb fun y hy => (connectedComponentIn_subset R z (hline ▸ hy)).2
  rw [hline] at hnc
  set Z := connectedComponentIn R z with hZdef
  set e := hp.pieceAt w₀ C.surface z hzS
  have heq : _ = Z := TwoSidedCut.inter_pieceSet_eq hp w₀ honce hz (e := e) ⟨hzS, rfl⟩
  by_cases hb : χ.base = Icc (-1) 1
  · exact hnc (heq ▸ (χ.isCompact_of_base hb).inter_right (C.isClosed_pieceSet hp w₀ e))
  obtain ⟨hbu, -, htr⟩ := χ.shape.resolve_left hb
  obtain ⟨θ, c, -, hθ0, hrange, hmove, -, hc⟩ := TwoSidedCut.exists_periodic_rim hp hS hzb
  rw [hline] at hrange hc
  have hcz : c • z ∈ Z := hrange.le ⟨1, by rw [← hθ0, ← hmove, zero_add]⟩
  have hcZ : ∀ y, c • y ∈ Z ↔ y ∈ Z := fun y => by
    have himg : (c • ·) '' Z = Z := (image_connectedComponentIn_preimage c hzR).trans
      (connectedComponentIn_eq hcz).symm
    conv_lhs => rw [← himg]
    exact (MulAction.injective c).mem_set_image
  have hcP : c • connectedComponentIn (p ⁻¹' K) w = connectedComponentIn (p ⁻¹' K) w := by
    have hw : p w ∈ K := by
      by_contra h
      rw [connectedComponentIn_eq_empty (F := p ⁻¹' K) (x := w) h] at hz
      exact hz
    rw [show connectedComponentIn (p ⁻¹' K) w = _ from connectedComponentIn_eq hz, ← image_smul,
      image_connectedComponentIn_preimage c hzR.2]
    refine (connectedComponentIn_eq ?_).symm
    rw [← connectedComponentIn_eq hz]
    exact (heq.ge hcz).1
  obtain ⟨n, hn⟩ := htr c hcP
  have hdom : ∀ x ∈ χ.domain, ∀ m : ℝ, x + (m, 0) ∈ χ.domain := fun x hx m => by
    refine ⟨by simp [hbu], ?_⟩
    simpa using hx.2
  have hn0 : n ≠ 0 := fun h0 => by
    obtain ⟨x, hx⟩ := χ.exists_eq hz
    have h1 := hn x x (by simp [h0])
    exact hc hnc (Subtype.ext (Homeomorph.ext (congrFun (hp.isCoveringMap.eq_of_comp_eq
      c.1.continuous continuous_id (funext c.2) (χ.chart x : W) h1.symm))))
  -- the line is moved along the strip both ways
  have hinv : ∀ x ∈ χ.pull Z, x + ((n : ℝ), 0) ∈ χ.pull Z ∧ x - ((n : ℝ), 0) ∈ χ.pull Z := by
    rintro x ⟨h, hx⟩
    have hm : x - ((n : ℝ), 0) ∈ χ.domain := by
      have := hdom x h (-n)
      rwa [sub_eq_add_neg, Prod.neg_mk, neg_zero]
    refine ⟨⟨hdom x h n, ?_⟩, hm, (hcZ _).1 ?_⟩
    · rw [hn ⟨x, h⟩ ⟨_, hdom x h n⟩ rfl]
      exact (hcZ _).2 hx
    · rw [← hn ⟨_, hm⟩ ⟨x, h⟩ (by simp)]
      exact hx
  obtain ⟨x₀, hx₀⟩ : (χ.pull Z).Nonempty := by
    obtain ⟨x, hx⟩ := χ.exists_eq hz
    exact ⟨x, χ.mem_pull_iff.2 (hx.symm ▸ mem_connectedComponentIn hzR)⟩
  have hk : ∀ k : ℕ, x₀ + ((k * n : ℝ), 0) ∈ χ.pull Z ∧ x₀ - ((k * n : ℝ), 0) ∈ χ.pull Z := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, ← Prod.zero_eq_mk, add_zero, sub_zero]
      exact ⟨hx₀, hx₀⟩
    | succ k ih =>
      have h1 := (hinv _ ih.1).1
      have h2 := (hinv _ ih.2).2
      constructor
      · convert h1 using 1
        refine Prod.ext ?_ (by simp)
        simp only [Prod.fst_add]
        push_cast
        ring
      · convert h2 using 1
        refine Prod.ext ?_ (by simp)
        simp only [Prod.fst_sub]
        push_cast
        ring
  -- but it does not cross the bar
  have hm : ¬ Disjoint (connectedComponentIn R t) (p ⁻¹' D) :=
    not_disjoint_iff.2 ⟨t, mem_connectedComponentIn htR, htD⟩
  set e' := hp.pieceAt w₀ C.surface t htS
  obtain ⟨hcpt, hpc, -, -, -, ⟨s, hs, hs2⟩, ⟨s', hs', hs'2⟩, -⟩ :=
    χ.bar hp w₀ hS hK hKb hO hOK hfr honce hspan hrim ht (e := e') ⟨htS, rfl⟩ hm
  obtain ⟨a, b, hab⟩ : ∃ a b, ∀ x ∈ χ.pull (hp.pieceSet w₀ e'), x.1 ∈ Icc a b := by
    obtain ⟨a, ha⟩ := (hcpt.image continuous_fst).bddBelow
    obtain ⟨b, hb⟩ := (hcpt.image continuous_fst).bddAbove
    exact ⟨a, b, fun x hx => ⟨ha ⟨x, hx, rfl⟩, hb ⟨x, hx, rfl⟩⟩⟩
  have hne : e ≠ e' := fun h => disjoint_left.1 hd
    (heq.le ⟨ht, h ▸ ⟨htS, rfl⟩⟩) htD
  have hdis : Disjoint (χ.pull Z) (χ.pull (hp.pieceSet w₀ e')) :=
    disjoint_left.2 fun x ⟨h, hx⟩ ⟨_, hx'⟩ => hne ((heq.ge hx).2.2.symm.trans hx'.2)
  have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs hn0
  obtain ⟨k, hk'⟩ := exists_nat_gt (|x₀.1 - a| + |b - x₀.1|)
  have hbig : |x₀.1 - a| + |b - x₀.1| < |(k * n : ℝ)| := by
    rw [abs_mul, Nat.abs_cast]
    exact hk'.trans_le (le_mul_of_one_le_right (Nat.cast_nonneg k) hn')
  have hZc : IsPreconnected (χ.pull Z) := χ.isPreconnected_pull (by
    rw [inter_eq_right.2 fun y hy => (heq.ge hy).1]
    exact isPreconnected_connectedComponentIn)
  have hZd : χ.pull Z ⊆ univ ×ˢ Icc (-1) 1 := fun x hx => ⟨trivial, (χ.pull_subset Z hx).2⟩
  rcases le_total 0 (k * n : ℝ) with h | h
  · rw [abs_of_nonneg h] at hbig
    exact not_isPreconnected_across (χ.isClosed_pull (C.isClosed_pieceSet hp w₀ e')) hpc hs hs2
      hs' hs'2 hZd hdis hab (hk k).2 (hk k).1
      (by show x₀.1 - k * n < a; linarith [le_abs_self (x₀.1 - a), abs_nonneg (b - x₀.1)])
      (by show b < x₀.1 + k * n; linarith [le_abs_self (b - x₀.1), abs_nonneg (x₀.1 - a)]) hZc
  · rw [abs_of_nonpos h] at hbig
    exact not_isPreconnected_across (χ.isClosed_pull (C.isClosed_pieceSet hp w₀ e')) hpc hs hs2
      hs' hs'2 hZd hdis hab (hk k).1 (hk k).2
      (by show x₀.1 + k * n < a; linarith [le_abs_self (x₀.1 - a), abs_nonneg (b - x₀.1)])
      (by show b < x₀.1 - k * n; linarith [le_abs_self (b - x₀.1), abs_nonneg (x₀.1 - a)]) hZc

include hloc hS hK hKb hO hOK hfr hDO honce hspan hrim in
/-- What a piece has beside a bar is bounded. -/
theorem exists_bound {t : W} (ht : t ∈ connectedComponentIn (p ⁻¹' K) w) (htS : p t ∈ C.surface)
    (htD : p t ∈ D) (v : Piece (p w₀) C.surfaceᶜ) :
    ∃ A B, χ.pull ((connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ v) \ p ⁻¹' O) ⊆
      Icc A B ×ˢ univ := by
  by_cases hb : χ.base = Icc (-1) 1
  · exact ⟨-1, 1, fun x hx => ⟨hb ▸ (χ.pull_subset _ hx).1, mem_univ _⟩⟩
  set Q := χ.pull ((connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ v) \ p ⁻¹' O)
  rcases Q.eq_empty_or_nonempty with hQ | ⟨x₀, hx₀⟩
  · exact ⟨0, 0, hQ ▸ empty_subset _⟩
  set e' := hp.pieceAt w₀ C.surface t htS
  obtain ⟨hcpt, hpc, -, -, -, ⟨s, hs, hs2⟩, ⟨s', hs', hs'2⟩, -⟩ :=
    χ.bar hp w₀ hS hK hKb hO hOK hfr honce hspan hrim ht (e := e') ⟨htS, rfl⟩
      (not_disjoint_iff.2 ⟨t, mem_connectedComponentIn
        ⟨htS, connectedComponentIn_subset (p ⁻¹' K) w ht⟩, htD⟩)
  obtain ⟨a, ha⟩ := (hcpt.image continuous_fst).bddBelow
  obtain ⟨b, hb'⟩ := (hcpt.image continuous_fst).bddAbove
  have hQc : IsPreconnected Q := χ.isPreconnected_pull (by
    rw [inter_eq_right.2 (sdiff_subset.trans inter_subset_left)]
    obtain ⟨h, hx⟩ := hx₀
    rw [← hx.1.2.2, ← C.connectedComponentIn_preimage_compl hp w₀ hx.1.2.1]
    exact isPreconnected_diff_inter_piece hp w₀ hloc hS hKb hO hOK hfr hDO χ.isPreconnected_diff
      honce (fun z hz => isPreconnected_arc_diff hp hS hK hKb hO hOK hfr hspan hrim hz) _)
  have hQd : Q ⊆ univ ×ˢ Icc (-1) 1 := fun x hx => ⟨trivial, (χ.pull_subset _ hx).2⟩
  -- the moved bars
  have hbar : ∀ m : ℤ, ∀ x ∈ Q, ∀ y ∈ Q, x.1 < a + m → b + m < y.1 → False := by
    intro m x hx y hy hxa hby
    set f : ℝ × ℝ → ℝ × ℝ := fun z => z + ((m : ℝ), 0)
    have hsub : f '' χ.pull (hp.pieceSet w₀ e') ⊆ χ.pull (p ⁻¹' C.surface) := by
      rintro _ ⟨z, ⟨h, hz⟩, rfl⟩
      exact (χ.add_mem_pull_iff hb m).2 ⟨h, hz.1⟩
    refine not_isPreconnected_across (hcpt.image (by fun_prop : Continuous f)).isClosed
      (hpc.image f (by fun_prop : Continuous f).continuousOn) ⟨s, hs, rfl⟩ (by simp [f, hs2])
      ⟨s', hs', rfl⟩ (by simp [f, hs'2]) hQd ?_ (a := a + m) (b := b + m) ?_ hx hy hxa hby hQc
    · refine disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨_, hzS⟩ := hsub hz'
      obtain ⟨_, hzQ⟩ := hz
      exact hzQ.1.2.1 hzS
    · rintro _ ⟨z, hz, rfl⟩
      have h1 := ha ⟨z, hz, rfl⟩
      have h2 := hb' ⟨z, hz, rfl⟩
      constructor <;> simp [f] <;> linarith
  refine ⟨a + (⌊x₀.1 - b⌋ - 1 : ℤ), b + (⌈x₀.1 - a⌉ + 1 : ℤ), fun x hx => ⟨⟨?_, ?_⟩, mem_univ _⟩⟩
  · by_contra! h
    refine hbar _ x hx x₀ hx₀ h ?_
    push_cast
    linarith [Int.floor_le (x₀.1 - b)]
  · by_contra! h
    refine hbar _ x₀ hx₀ x hx ?_ h
    push_cast
    linarith [Int.le_ceil (x₀.1 - a)]

end CuspBox

variable (hbox : ∀ w ∈ p ⁻¹' K, Disjoint (connectedComponentIn (p ⁻¹' K) w) (p ⁻¹' O) ∨
  Nonempty (CuspBox p (connectedComponentIn (p ⁻¹' K) w) D O))

include hp hloc hS hK hKb hO hOK hfr hDO honce hspan hrim hbox in
/-- **What a lifted cusp component leaves in a piece** is connected off the edges, and where it is
crossed it is a rectangle with one bar or two. -/
theorem crossing_regions (u : W) (hu : p u ∉ C.surface) (hw : p w ∈ K) :
    let P := connectedComponentIn (p ⁻¹' K) w
    let R := connectedComponentIn (p ⁻¹' C.surfaceᶜ) u
    let Q := (P ∩ R) \ p ⁻¹' O
    let E := P ∩ closure R ∩ p ⁻¹' C.surface
    let T := P ∩ closure R ∩ p ⁻¹' D
    IsPreconnected Q ∧
      ((T ∩ p ⁻¹' C.surface).Nonempty →
        IsCompact (P ∩ closure R) ∧
        (∀ z ∈ E, ¬ Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z) (p ⁻¹' D)) ∧
        (∀ a ∈ E, ∀ b ∈ E, ∀ z ∈ E, b ∈ connectedComponentIn (p ⁻¹' C.surface) a ∨
          z ∈ connectedComponentIn (p ⁻¹' C.surface) a ∨
            z ∈ connectedComponentIn (p ⁻¹' C.surface) b) ∧
        (∀ a ∈ E, E ⊆ connectedComponentIn (p ⁻¹' C.surface) a →
          (closure Q ∩ p ⁻¹' (O \ (D ∪ C.surface))).Nonempty) ∧
        ∀ a ∈ T, ∀ b ∈ T, ∀ z ∈ T, b ∈ connectedComponentIn (p ⁻¹' D) a ∨
          z ∈ connectedComponentIn (p ⁻¹' D) a ∨ z ∈ connectedComponentIn (p ⁻¹' D) b) := by
  intro P R Q E T
  have hdiff : IsPreconnected (P \ p ⁻¹' O) := by
    rcases hbox w hw with h | ⟨⟨χ⟩⟩
    · rw [sdiff_eq_left.2 h]
      exact isPreconnected_connectedComponentIn
    · exact χ.isPreconnected_diff
  have hQc : IsPreconnected Q := isPreconnected_diff_inter_piece hp u hloc hS hKb hO hOK hfr hDO
    hdiff honce (fun z hz => isPreconnected_arc_diff hp hS hK hKb hO hOK hfr hspan hrim hz) u
  refine ⟨hQc, ?_⟩
  rintro ⟨t, ⟨⟨htP, htR⟩, htD⟩, htS⟩
  obtain ⟨χ⟩ := (hbox w hw).resolve_left fun h => disjoint_left.1 h htP (hDO htD)
  set v := hp.pieceAt u C.surfaceᶜ u hu
  have hR : R = hp.pieceSet u v := C.connectedComponentIn_preimage_compl hp u hu
  have hreg : closure R = C.region hp u v := hR ▸ C.closure_pieceSet_compl hp u v
  have hmeet : ∀ z ∈ E, ¬ Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z) (p ⁻¹' D) :=
    fun z hz => χ.meets_sides hp u hS hK hKb hO hOK hfr honce hspan hrim htP htS htD hz.1.1 hz.2
  have hend : ∀ z ∈ E, ∀ hzS : p z ∈ C.surface, C.minus (hp.pieceAt u C.surface z hzS) = v ∨
      C.plus (hp.pieceAt u C.surface z hzS) = v := fun z hz hzS =>
    C.eq_end_of_mem_region hp u ⟨hzS, rfl⟩ (hreg ▸ hz.1.2)
  have hbar := fun z (hz : z ∈ E) => χ.bar hp u hS hK hKb hO hOK hfr honce hspan hrim hz.1.1
    (e := hp.pieceAt u C.surface z hz.2) ⟨hz.2, rfl⟩ (hmeet z hz)
  set S : Set (ℝ × ℝ) := univ ×ˢ Ioo (-1) 1
  set Q₂ := χ.pull ((P ∩ hp.pieceSet u v) \ p ⁻¹' O)
  have hQQ : Q = (P ∩ hp.pieceSet u v) \ p ⁻¹' O := by rw [← hR]
  have hsides := fun z (hz : z ∈ E) (a b : ℝ)
      (hab : ∀ x ∈ χ.pull (hp.pieceSet u (hp.pieceAt u C.surface z hz.2)), x.1 ∈ Icc a b) =>
    let h := hbar z hz
    χ.exists_bar_sides hp u hloc hS hKb hO hOK (hend z hz hz.2) hab h.2.1 h.2.2.2.1 h.2.2.1
      h.2.2.2.2.2.1.choose_spec.1 h.2.2.2.2.2.1.choose_spec.2
      h.2.2.2.2.2.2.1.choose_spec.1 h.2.2.2.2.2.2.1.choose_spec.2 (hQQ ▸ hQc)
  -- bounds of the bars
  have hbd : ∀ z (hz : z ∈ E), ∃ a b, ∀ x ∈ χ.pull
      (hp.pieceSet u (hp.pieceAt u C.surface z hz.2)), x.1 ∈ Icc a b := fun z hz => by
    obtain ⟨a, ha⟩ := ((hbar z hz).1.image continuous_fst).bddBelow
    obtain ⟨b, hb⟩ := ((hbar z hz).1.image continuous_fst).bddAbove
    exact ⟨a, b, fun x hx => ⟨ha ⟨x, hx, rfl⟩, hb ⟨x, hx, rfl⟩⟩⟩
  -- the bars are beside the part in the piece
  have hclE : ∀ z ∈ E, z ∈ closure Q := fun z hz => by
    obtain ⟨hc, -, hi, -, -, -, -, hcl⟩ := hbar z hz
    obtain ⟨a, b, hab⟩ := hbd z hz
    obtain ⟨l, r, -, -, -, -, -, -, -, -, -, -, -, -, -, hcQ⟩ := hsides z hz a b hab
    refine closure_minimal ?_ isClosed_closure (hcl ⟨hz.1.1, hz.2, rfl⟩)
    rintro y ⟨⟨hyP, hye⟩, hyD⟩
    obtain ⟨x, rfl⟩ := χ.exists_eq hyP
    have hn := mt (χ.mem_side x).2 hyD
    rw [not_or] at hn
    rw [hQQ]
    exact closure_mono inter_subset_right (χ.chart_mem_closure (hcQ ⟨⟨trivial,
      lt_of_le_of_ne x.2.2.1 fun e => hn.1 e.symm, lt_of_le_of_ne x.2.2.2 hn.2⟩,
      χ.mem_pull_iff.2 hye⟩))
  have hclP : P ∩ closure R ⊆ closure Q := fun y hy => by
    by_cases hyS : p y ∈ C.surface
    · exact hclE y ⟨hy, hyS⟩
    have hyR : y ∈ R := by
      have := hreg ▸ hy.2
      exact hR ▸ this.resolve_right fun ⟨h, _⟩ => hyS h
    obtain ⟨x, rfl⟩ := χ.exists_eq hy.1
    have hx : (x : ℝ × ℝ) ∈ closure (χ.pull (P \ p ⁻¹' O)) := by
      rw [χ.pull_inner, χ.closure_inner]
      exact x.2
    have hopen : IsOpen R := hR ▸ C.isOpen_pieceSet_compl hp u v
    refine closure_mono ?_
      (hopen.inter_closure ⟨hyR, closure_mono inter_subset_right (χ.chart_mem_closure hx)⟩)
    rintro a ⟨haR, haP, haO⟩
    exact ⟨⟨haP, haR⟩, haO⟩
  obtain ⟨A, B, hAB⟩ := χ.exists_bound hp u hloc hS hK hKb hO hOK hfr hDO honce hspan hrim
    htP htS htD v
  refine ⟨?_, hmeet, ?_, ?_, ?_⟩
  · -- bounded
    refine χ.isCompact_inter isClosed_closure (a := A) (b := B) fun x ⟨h, hx⟩ => ?_
    exact closure_minimal hAB (isClosed_Icc.prod isClosed_univ) (χ.mem_closure_pull (x := ⟨x, h⟩)
      (closure_mono (subset_inter (sdiff_subset.trans inter_subset_left) hQQ.le)
        (hclP ⟨(χ.chart _).2, hx⟩)))
  · -- two bars at most
    have two : ∀ a (ha : a ∈ E), ∀ b (hb : b ∈ E) (l₁ r₁ l₂ r₂ : Set (ℝ × ℝ)), IsOpen l₁ →
        IsOpen r₁ → IsOpen l₂ → IsOpen r₂ → Disjoint l₁ r₁ → Disjoint l₂ r₂ →
        l₁ ∪ r₁ = S \ χ.pull (hp.pieceSet u (hp.pieceAt u C.surface a ha.2)) →
        l₂ ∪ r₂ = S \ χ.pull (hp.pieceSet u (hp.pieceAt u C.surface b hb.2)) →
        IsPreconnected r₁ →
        S ∩ χ.pull (hp.pieceSet u (hp.pieceAt u C.surface a ha.2)) ⊆ closure r₁ →
        Q₂ ⊆ l₁ → Q₂ ⊆ l₂ →
        S ∩ χ.pull (hp.pieceSet u (hp.pieceAt u C.surface a ha.2)) ⊆ closure Q₂ →
        S ∩ χ.pull (hp.pieceSet u (hp.pieceAt u C.surface b hb.2)) ⊆ closure Q₂ →
        (r₁ ∩ r₂).Nonempty → b ∈ connectedComponentIn (p ⁻¹' C.surface) a := by
      intro a ha b hb l₁ r₁ l₂ r₂ o1 o2 o3 o4 d1 d2 e1 e2 c k q1 q2 k1 k2 far
      by_contra hne
      refine false_of_same_hand o1 o2 o3 o4 d1 d2 e1 e2 (hbar a ha).2.2.2.1 (hbar b hb).2.2.2.1
        (hbar a ha).2.2.2.2.1 (disjoint_left.2 fun x ⟨h, hx⟩ ⟨_, hx'⟩ => hne ?_) c k q1 q2 k1 k2 far
      rw [C.connectedComponentIn_preimage_surface hp u ha.2]
      exact ⟨hb.2, hx'.2.symm.trans hx.2⟩
    intro a ha b hb z hz
    obtain ⟨a₁, b₁, h₁⟩ := hbd a ha
    obtain ⟨a₂, b₂, h₂⟩ := hbd b hb
    obtain ⟨a₃, b₃, h₃⟩ := hbd z hz
    obtain ⟨l₁, r₁, ol₁, or₁, cl₁, cr₁, d₁, e₁, fl₁, fr₁, kl₁, kr₁, -, -, s₁, q₁⟩ :=
      hsides a ha a₁ b₁ h₁
    obtain ⟨l₂, r₂, ol₂, or₂, cl₂, cr₂, d₂, e₂, fl₂, fr₂, kl₂, kr₂, -, -, s₂, q₂⟩ :=
      hsides b hb a₂ b₂ h₂
    obtain ⟨l₃, r₃, ol₃, or₃, -, -, d₃, e₃, fl₃, fr₃, -, -, -, -, s₃, q₃⟩ := hsides z hz a₃ b₃ h₃
    have hzero : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    have farR : ∀ {b b' : ℝ} {r r' : Set (ℝ × ℝ)}, Ioi b ×ˢ Ioo (-1) 1 ⊆ r →
        Ioi b' ×ˢ Ioo (-1) 1 ⊆ r' → (r ∩ r').Nonempty := fun {b b'} _ _ h h' =>
      ⟨(max b b' + 1, 0), h ⟨lt_of_le_of_lt (le_max_left b b') (lt_add_one _), hzero⟩,
        h' ⟨lt_of_le_of_lt (le_max_right b b') (lt_add_one _), hzero⟩⟩
    have farL : ∀ {b b' : ℝ} {r r' : Set (ℝ × ℝ)}, Iio b ×ˢ Ioo (-1) 1 ⊆ r →
        Iio b' ×ˢ Ioo (-1) 1 ⊆ r' → (r ∩ r').Nonempty := fun {b b'} _ _ h h' =>
      ⟨(min b b' - 1, 0), h ⟨lt_of_lt_of_le (sub_one_lt _) (min_le_left b b'), hzero⟩,
        h' ⟨lt_of_lt_of_le (sub_one_lt _) (min_le_right b b'), hzero⟩⟩
    have u₁ := (union_comm r₁ l₁).trans e₁
    have u₂ := (union_comm r₂ l₂).trans e₂
    have u₃ := (union_comm r₃ l₃).trans e₃
    rcases s₁ with s₁ | s₁ <;> rcases s₂ with s₂ | s₂
    · exact .inl (two a ha b hb _ _ _ _ ol₁ or₁ ol₂ or₂ d₁ d₂ e₁ e₂ cr₁ kr₁ s₁ s₂ q₁ q₂
        (farR fr₁ fr₂))
    · rcases s₃ with s₃ | s₃
      · exact .inr (.inl (two a ha z hz _ _ _ _ ol₁ or₁ ol₃ or₃ d₁ d₃ e₁ e₃ cr₁ kr₁ s₁ s₃ q₁ q₃
          (farR fr₁ fr₃)))
      · exact .inr (.inr (two b hb z hz _ _ _ _ or₂ ol₂ or₃ ol₃ d₂.symm d₃.symm u₂ u₃
          cl₂ kl₂ s₂ s₃ q₂ q₃ (farL fl₂ fl₃)))
    · rcases s₃ with s₃ | s₃
      · exact .inr (.inr (two b hb z hz _ _ _ _ ol₂ or₂ ol₃ or₃ d₂ d₃ e₂ e₃ cr₂ kr₂ s₂ s₃ q₂ q₃
          (farR fr₂ fr₃)))
      · exact .inr (.inl (two a ha z hz _ _ _ _ or₁ ol₁ or₃ ol₃ d₁.symm d₃.symm u₁ u₃
          cl₁ kl₁ s₁ s₃ q₁ q₃ (farL fl₁ fl₃)))
    · exact .inl (two a ha b hb _ _ _ _ or₁ ol₁ or₂ ol₂ d₁.symm d₂.symm u₁ u₂ cl₁ kl₁
        s₁ s₂ q₁ q₂ (farL fl₁ fl₂))
  · -- one bar: an end of a rectangle
    intro a ha hone
    obtain ⟨a₁, b₁, h₁⟩ := hbd a ha
    set K₁ := χ.pull (hp.pieceSet u (hp.pieceAt u C.surface a ha.2))
    have hab : ∀ x ∈ K₁, x.1 ∈ Icc (if χ.base = Icc (-1) 1 then -1 else a₁)
        (if χ.base = Icc (-1) 1 then 1 else b₁) := fun x hx => by
      split_ifs with hb
      · exact hb ▸ (χ.pull_subset _ hx).1
      · exact h₁ x hx
    obtain ⟨l, r, ol, or', -, -, d, hcov, fl, fr, -, -, il, ir, s, q⟩ := hsides a ha _ _ hab
    have hfill : ∀ H : Set (ℝ × ℝ), IsPreconnected (χ.inner ∩ H) → Q₂ ⊆ H → H ⊆ S \ K₁ →
        χ.inner ∩ H ⊆ closure Q₂ := by
      intro H hH hQH hHK
      have hopen : IsOpen (χ.inner \ χ.pull Rᶜ) := (isOpen_interior.prod isOpen_Ioo).sdiff
        (χ.isClosed_pull (hR ▸ C.isOpen_pieceSet_compl hp u v).isClosed_compl)
      have hsub : χ.inner ∩ H ⊆ χ.inner \ χ.pull Rᶜ ∪ (closure Q₂)ᶜ := by
        rintro x ⟨hxi, hxH⟩
        by_cases hxQ : x ∈ closure Q₂
        · refine .inl ⟨hxi, fun ⟨h, hxR⟩ => (hHK hxH).2 ⟨h, ?_⟩⟩
          have hy : (χ.chart ⟨x, h⟩ : W) ∈ closure R :=
            closure_mono (fun y hy => hR ▸ hy.2.1.2) (χ.chart_mem_closure hxQ)
          have hyS : p (χ.chart ⟨x, h⟩) ∈ C.surface := by
            have := hreg ▸ hy
            exact by_contra fun hn => hxR (hR ▸ this.resolve_right fun ⟨hS', _⟩ => hn hS')
          have := hone ⟨⟨(χ.chart _).2, hy⟩, hyS⟩
          rwa [C.connectedComponentIn_preimage_surface hp u ha.2] at this
        · exact .inr hxQ
      have hQin : χ.inner \ χ.pull Rᶜ ⊆ Q₂ := fun x ⟨hxi, hxR⟩ => by
        obtain ⟨h, hx⟩ := χ.pull_inner.ge hxi
        exact ⟨h, ⟨hx.1, hR ▸ not_not.1 fun hn => hxR ⟨h, hn⟩⟩, hx.2⟩
      obtain ⟨y, hy⟩ : Q₂.Nonempty := closure_nonempty_iff.1
        ((hbar a ha).2.2.2.2.1.mono q)
      have hyi : y ∈ χ.inner := χ.pull_subset_inner disjoint_sdiff_left hy
      exact (hH.subset_left_of_subset_union hopen isClosed_closure.isOpen_compl
        (disjoint_left.2 fun x hx hx' => hx' (subset_closure (hQin hx))) hsub
        ⟨y, ⟨hyi, hQH hy⟩, hyi, fun ⟨h, hn⟩ => hn (hR ▸ hy.2.1.2)⟩).trans
        (fun x hx => subset_closure (hQin hx))
    -- on a strip the part would be unbounded
    have hrect : χ.base = Icc (-1) 1 := by
      by_contra hb
      obtain ⟨hbu, -, -⟩ := χ.shape.resolve_left hb
      rw [if_neg hb] at fl fr
      have hi : ∀ x : ℝ, (x, (0 : ℝ)) ∈ χ.inner := fun x => by
        refine ⟨?_, by norm_num⟩
        simp [hbu]
      rcases s with s | s
      · have h := hfill l il s (hcov ▸ subset_union_left) ⟨hi _, fl
          (show (min a₁ A - 1, (0 : ℝ)) ∈ Iio a₁ ×ˢ Ioo (-1 : ℝ) 1 from
            ⟨mem_Iio.2 (by linarith [min_le_left a₁ A]), by norm_num⟩)⟩
        have := (closure_minimal hAB (isClosed_Icc.prod isClosed_univ) h).1.1
        linarith [min_le_right a₁ A, show A ≤ min a₁ A - 1 from this]
      · have h := hfill r ir s (hcov ▸ subset_union_right) ⟨hi _, fr
          (show (max b₁ B + 1, (0 : ℝ)) ∈ Ioi b₁ ×ˢ Ioo (-1 : ℝ) 1 from
            ⟨mem_Ioi.2 (by linarith [le_max_left b₁ B]), by norm_num⟩)⟩
        have := (closure_minimal hAB (isClosed_Icc.prod isClosed_univ) h).1.2
        linarith [le_max_right b₁ B, show max b₁ B + 1 ≤ B from this]
    rw [if_pos hrect] at fl fr
    -- the edge at that hand
    have hedge : ∀ H H' : Set (ℝ × ℝ), ∀ σ : ℝ, (σ = -1 ∨ σ = 1) → IsOpen H → IsOpen H' →
        Disjoint H H' → H ∪ H' = S \ K₁ → χ.inner ∩ H ⊆ closure Q₂ →
        (∀ x ∈ S, σ * σ < σ * x.1 → x ∈ H) →
        (closure Q ∩ p ⁻¹' (O \ (D ∪ C.surface))).Nonempty := by
      intro H H' σ hσ oH oH' dH eH hH hfar
      set y : ℝ × ℝ := (σ, 0)
      have hyS : y ∈ S := ⟨trivial, by norm_num [y]⟩
      have hyd : y ∈ χ.domain := ⟨by rw [hrect]; rcases hσ with rfl | rfl <;> norm_num [y],
        by norm_num [y]⟩
      have hyO : p (χ.chart ⟨y, hyd⟩) ∈ O := (χ.mem_outer _).2 (.inr (by
        show y.1 ∈ frontier χ.base
        rw [hrect, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
        exact hσ))
      have hyn : p (χ.chart ⟨y, hyd⟩) ∉ D := fun h => by
        rcases (χ.mem_side _).1 h with h | h <;> norm_num [y] at h
      have hyns : p (χ.chart ⟨y, hyd⟩) ∉ C.surface := fun h =>
        hyn (hfr ⟨⟨h, connectedComponentIn_subset (p ⁻¹' K) w (χ.chart _).2⟩, hyO⟩)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
        ((isOpen_univ.prod isOpen_Ioo).sdiff (χ.isClosed_pull (C.isClosed_pieceSet hp u
          (hp.pieceAt u C.surface a ha.2))))
        y ⟨hyS, fun ⟨_, h⟩ => hyns h.1⟩
      have hyH : y ∈ H := by
        refine (convex_ball y ε).isPreconnected.subset_left_of_subset_union oH oH' dH
          (hball.trans eH.ge) ?_ (Metric.mem_ball_self hε)
        refine ⟨(σ + σ * (ε / 2), 0), ?_, hfar _ ⟨trivial, by norm_num⟩ ?_⟩
        · rw [Metric.mem_ball, Prod.dist_eq]
          rcases hσ with rfl | rfl <;> simp [y, abs_of_pos hε] <;> linarith
        · rcases hσ with rfl | rfl <;> norm_num <;> linarith
      have hycl : y ∈ closure Q₂ := closure_minimal (fun x hx => hH ⟨hx.2, hx.1⟩) isClosed_closure
        (oH.inter_closure ⟨hyH, χ.closure_inner.ge hyd⟩)
      refine ⟨χ.chart ⟨y, hyd⟩, ?_, hyO, fun h => h.elim hyn hyns⟩
      rw [hQQ]
      exact closure_mono inter_subset_right (χ.chart_mem_closure hycl)
    rcases s with s | s
    · exact hedge l r (-1) (.inl rfl) ol or' d hcov (hfill l il s (hcov ▸ subset_union_left))
        fun x hx h => fl ⟨by simp at h ⊢; linarith, hx.2⟩
    · exact hedge r l 1 (.inr rfl) or' ol d.symm ((union_comm r l).trans hcov)
        (hfill r ir s (hcov ▸ subset_union_right))
        fun x hx h => fr ⟨by simpa using h, hx.2⟩
  · -- two sides at most
    intro a ha b hb z hz
    obtain ⟨xa, rfl⟩ := χ.exists_eq ha.1.1
    obtain ⟨xb, rfl⟩ := χ.exists_eq hb.1.1
    obtain ⟨xz, rfl⟩ := χ.exists_eq hz.1.1
    rcases (χ.mem_side xa).1 ha.2 with h | h <;> rcases (χ.mem_side xb).1 hb.2 with h' | h' <;>
      rcases (χ.mem_side xz).1 hz.2 with h'' | h''
    all_goals first
      | exact .inl (χ.mem_component_side (h.trans h'.symm) ha.2)
      | exact .inr (.inl (χ.mem_component_side (h.trans h''.symm) ha.2))
      | exact .inr (.inr (χ.mem_component_side (h'.trans h''.symm) hb.2))

end Manifold3.Pattern

end

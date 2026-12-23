/-
Changing a homomorphism of the group of the framed link of a clasper at one slot of a node.
-/
import Canon.Knot.NullType.Witnesses.SlotRegion
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.FurtherTheory.HomologyCylinders.TransportTwist
import Canon.Lemmas.FiniteTypeFoundations.Topology.NodeCircle
import Canon.Lemmas.StatementNotions.NullType.NodeTwist

/-!
# Twisting a homomorphism at one slot of a node

A homomorphism from the group of the framed link of a clasper is the holonomy of a path transport.
At one slot of a node it can be changed by an element of a commutative normal subgroup.  Near the
slot the transport is multiplied by the power of this element whose exponent is the winding number
round the component, and elsewhere it stays the same.

## Main results

* `StatementNotions.NullType.exists_slotTwist`: the changed transport and its values on the meridians
  and the parallels of the link.
-/

open Set Clasper FundamentalGroup
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.NullType

/-! ### Arcs of the circle -/

/-- The real part of the points of the unit circle on an arc round the point `1` and off it. -/
theorem re_exp_arc {θ r : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (r ≤ θ ∨ 1 - θ ≤ r → Real.cos (2 * Real.pi * θ) ≤ (Circle.exp (2 * Real.pi * r) : ℂ).re) ∧
      (θ ≤ r → r ≤ 1 - θ →
        (Circle.exp (2 * Real.pi * r) : ℂ).re ≤ Real.cos (2 * Real.pi * θ)) := by
  have hπ := Real.pi_pos
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 →
      (s ≤ θ → Real.cos (2 * Real.pi * θ) ≤ Real.cos (2 * Real.pi * s)) ∧
        (θ ≤ s → Real.cos (2 * Real.pi * s) ≤ Real.cos (2 * Real.pi * θ)) := fun s hs0 hs1 =>
    ⟨fun h => Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith),
      fun h => Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)⟩
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rcases le_total r (1 / 2) with hr | hr
  · exact ⟨fun h => (key r hr0 hr).1 (h.elim id fun h => by linarith),
      fun h _ => (key r hr0 hr).2 h⟩
  · have e : Real.cos (2 * Real.pi * r) = Real.cos (2 * Real.pi * (1 - r)) := by
      rw [← Real.cos_neg, ← Real.cos_add_two_pi]
      congr 1
      ring
    rw [e]
    exact ⟨fun h => (key (1 - r) (by linarith) (by linarith)).1 (by
        rcases h with h | h <;> linarith),
      fun _ h => (key (1 - r) (by linarith) (by linarith)).2 (by linarith)⟩

/-- The real part of the points of the unit circle on the arcs of a parallel. -/
theorem re_exp_arcs (r : I) :
    (((r : ℝ) ≤ 1 / 8 ∨ 7 / 8 ≤ (r : ℝ)) → 7 / 10 ≤ (Circle.exp (2 * Real.pi * r) : ℂ).re) ∧
      (1 / 8 ≤ (r : ℝ) → (r : ℝ) ≤ 7 / 8 → (Circle.exp (2 * Real.pi * r) : ℂ).re ≤ 71 / 100) := by
  have e : 2 * Real.pi * (1 / 8) = Real.pi / 4 := by ring
  obtain ⟨h1, h2⟩ := re_exp_arc (θ := 1 / 8) (by norm_num) (by norm_num) r.2.1 r.2.2
  rw [e, Real.cos_pi_div_four] at h1 h2
  have h3 : (7 / 5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h4 : √2 ≤ (71 / 50 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  exact ⟨fun h => le_trans (by linarith) (h1 (h.imp id fun h => by linarith)),
    fun h h' => (h2 h (by linarith)).trans (by linarith)⟩

/-- The points of a part of a path are points of the path. -/
theorem subpath_mem {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) {W : Set X} {a b : I}
    (hab : a ≤ b) (h : ∀ r, a ≤ r → r ≤ b → p r ∈ W) (r : I) : p.subpath a b r ∈ W := by
  have hr := mem_range_self (f := p.subpath a b) r
  rw [Path.range_subpath_of_le p a b hab] at hr
  obtain ⟨r', hr', e⟩ := hr
  exact e ▸ h r' hr'.1 hr'.2

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] {B : Subgroup G}

/-- Let a transport `ρ` differ from `τ` on the first and on the last part of a path by the values of
`c` in a commutative subgroup, and agree with it on the middle part, where `c` is trivial. -/
theorem toFun_eq_mul_of_subpath (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) {ρ τ c : PathTransport X G}
    (hc : ∀ {x y : X} (p : Path x y), c.toFun p ∈ B) {x y : X} (p : Path x y) {s t : I}
    (h1 : ρ.toFun (p.subpath 0 s) = τ.toFun (p.subpath 0 s) * c.toFun (p.subpath 0 s))
    (h2 : ρ.toFun (p.subpath s t) = τ.toFun (p.subpath s t)) (h2' : c.toFun (p.subpath s t) = 1)
    (h3 : ρ.toFun (p.subpath t 1) = τ.toFun (p.subpath t 1) * c.toFun (p.subpath t 1))
    (h : c.toFun (p.subpath 0 s) = 1 ∨ τ.toFun (p.subpath 0 s) ∈ B ∧ τ.toFun p ∈ B) :
    ρ.toFun p = τ.toFun p * c.toFun p := by
  have hsplit : ∀ θ : PathTransport X G, θ.toFun p =
      θ.toFun (p.subpath 0 s) * (θ.toFun (p.subpath s t) * θ.toFun (p.subpath t 1)) := fun θ => by
    rw [θ.map_subpath_mul, θ.map_subpath_mul, Path.subpath_zero_one, θ.map_cast]
  rcases h with h | ⟨h, hp⟩
  · rw [hsplit ρ, hsplit τ, hsplit c, h1, h2, h2', h3, h]
    simp only [mul_one, one_mul, mul_assoc]
  · have hB2 : τ.toFun (p.subpath s t) * τ.toFun (p.subpath t 1) ∈ B := by
      rw [hsplit τ] at hp
      exact (B.mul_mem_cancel_left h).1 hp
    have e := hB _ (hc (p.subpath 0 s)) _ hB2
    rw [hsplit ρ, h1, h2, h3, hsplit τ, hsplit c, h2', one_mul]
    calc _ = τ.toFun (p.subpath 0 s) * (c.toFun (p.subpath 0 s) *
          (τ.toFun (p.subpath s t) * τ.toFun (p.subpath t 1))) * c.toFun (p.subpath t 1) := by
          simp only [mul_assoc]
      _ = _ := by
          rw [e]
          simp only [mul_assoc]

/-! ### The solid tori near a slot -/

variable {nl nd nn ne : ℕ}

/-- The point with the coordinates `p` of the solid torus at the place `y`. -/
def placeTube {M : Type*} (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M)
    (y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (p : ℝ × ℂ) : M :=
  χ (endConstituent y) (slotRot (endSlot y) (stdTube p))

/-- The support of the winding function at the slot `k` of the node `v`. -/
def slotSupport {M : Type*} (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (v : Fin nn) (k : Fin 3) :
    Set M :=
  (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' windingSupport

/-- The support lies in the chart of the node near the slot. -/
theorem slotSupport_subset {M : Type*} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {v : Fin nn}
    {k : Fin 3} : slotSupport χ v k ⊆ χ (Sum.inr (Sum.inr v)) '' slotRegion k := by
  rintro _ ⟨q, hq, rfl⟩
  have hq' := windingSupport_subset_windingBox hq
  refine mem_image_of_mem _ (slotRot_mem_slotRegion (slotRot_mem_nodeDomain_of_mem_windingBox k hq')
    ?_ (hq'.2.trans (by norm_num)))
  rw [if_pos rfl]
  have h1 := (Complex.re_le_norm (q.2 - 1)).trans hq.2
  rw [Complex.sub_re, Complex.one_re] at h1
  linarith

/-- The solid torus at a slot of the node in the chart near the slot `k`. -/
theorem placeTube_node_mem {M : Type*} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {v : Fin nn}
    {i k : Fin 3} {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1)
    (h1 : (stdTube (t, w)).2.re < if i = k then 31 / 10 else 21 / 10) :
    placeTube χ (Sum.inr (Sum.inr (v, i))) (t, w) ∈ χ (Sum.inr (Sum.inr v)) '' slotRegion k :=
  mem_image_of_mem _ (slotRot_mem_slotRegion
    (slotRot_stdTube_mem_chartDomain_of_norm_le_two (nl := nl) (nd := nd)
      (Sum.inr (Sum.inr (v, i))) t (hw.trans one_le_two)) h1
    ((stdTube_bounds t hw).2.trans_lt (by norm_num)))

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {v : Fin nn} {k : Fin 3}

omit [T2Space M] in
include h in
/-- The solid torus at the other end of the edge in the chart near the slot `k`. -/
theorem placeTube_partner_mem {y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    (hy : ends y = ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2))
    {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) (h1 : stdTube (t, w) ∈ stdOverlap)
    (h2 : 21 / 10 < (stdTube (t, w)).2.re) (h3 : ‖(stdTube (t, w)).2 - 21 / 5‖ < 26 / 10) :
    placeTube χ y (t, w) ∈ χ (Sum.inr (Sum.inr v)) '' slotRegion k := by
  obtain ⟨hne, hed⟩ := (ne_and_edge_eq_iff ends _ _).2 hy
  have hov := stdOverlap_stdFlip_mem (twist (ends y).1) h1
  have hdom : slotRot k (stdFlip (twist (ends y).1) (stdTube (t, w))) ∈ nodeDomain :=
    Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _
      ⟨hov.1, by linarith [hov.2.1], hov.2.2.1, hov.2.2.2⟩⟩)
  refine ⟨_, slotRot_mem_slotRegion hdom ?_ (by rwa [norm_stdFlip_snd_sub_one]), ?_⟩
  · have h4 : (stdFlip (twist (ends y).1) (stdTube (t, w))).2.re =
        26 / 5 - (stdTube (t, w)).2.re := by
      unfold stdFlip
      split_ifs <;> simp [Complex.sub_re]
    rw [if_pos rfl, h4]
    linarith
  · exact ((h.2.2.2.2.2.2.1 _ _ _ _ (slotRot_stdTube_mem_chartDomain_of_norm_le_two y t
      (hw.trans one_le_two)) hdom).2 (Or.inr ⟨y, Sum.inr (Sum.inr (v, k)), hne, hed, rfl, rfl, _,
        h1, rfl, rfl⟩)).symm

omit [T2Space M] in
include h in
/-- The points of the solid tori in the support. -/
theorem of_placeTube_mem_slotSupport {y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {t : ℝ} {w : ℂ}
    (hw : ‖w‖ ≤ 1) (hy : placeTube χ y (t, w) ∈ slotSupport χ v k) :
    (endConstituent y = Sum.inr (Sum.inr v) ∧
        slotRot (endSlot y - k) (stdTube (t, w)) ∈ windingSupport) ∨
      ends y = ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2) ∧
        ‖(stdTube (t, w)).2 - 21 / 5‖ ≤ 2 := by
  obtain ⟨q, hq, e⟩ := hy
  have hq' := windingSupport_subset_windingBox hq
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ (slotRot_stdTube_mem_chartDomain_of_norm_le_two y t
    (hw.trans one_le_two)) (slotRot_mem_nodeDomain_of_mem_windingBox k hq')).1 e.symm with
    ⟨hc, e⟩ | ⟨x', y', hxy, hedge, hx', hy', q', hq'', e, e'⟩
  · refine Or.inl ⟨hc, ?_⟩
    have e1 : q = slotRot (endSlot y - k) (stdTube (t, w)) := slotRot_injective k (by
      rw [← e, slotRot_slotRot, add_sub_cancel])
    exact e1 ▸ hq
  · have h1 : endSlot x' = endSlot y := eq_of_slotRot_stdTube_eq hw hq'' e
    obtain rfl := eq_of_endConstituent_eq_of_endSlot_eq hx' h1
    obtain rfl := slotRot_injective _ e
    obtain rfl := eq_of_endConstituent_eq_of_endSlot_eq (y := Sum.inr (Sum.inr (v, k))) hy'
      (eq_of_slotRot_eq hq' (stdOverlap_stdFlip_mem _ hq'') e')
    refine Or.inr ⟨(ne_and_edge_eq_iff ends _ _).1 ⟨hxy, hedge⟩, ?_⟩
    rw [← norm_stdFlip_snd_sub_one, ← slotRot_injective k e']
    exact hq.2

/-! ### Meridians and parallels near a slot -/

/-- The point of the standard solid torus on its outermost meridian. -/
theorem stdTube_zero_coe (z : Circle) :
    stdTube (0, (z : ℂ)) ∈ stdOverlap ∧ 59 / 20 ≤ (stdTube (0, (z : ℂ))).2.re ∧
      (stdTube (0, (z : ℂ))).2.re ≤ 61 / 20 ∧ ‖(stdTube (0, (z : ℂ))).2 - 21 / 5‖ < 26 / 10 := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (Circle.norm_coe z).le)
  obtain ⟨-, h2, h3⟩ := stdTube_coords 0 (z : ℂ)
  rw [Real.cos_zero, mul_one] at h2
  rw [Real.sin_zero, mul_zero] at h3
  have h4 := (stdTube_bounds 0 (Circle.norm_coe z).le).1
  have h5 : (stdTube (0, (z : ℂ))).2 - 21 / 5 = ((-(6 / 5) + (z : ℂ).re / 20 : ℝ) : ℂ) :=
    Complex.ext (by rw [Complex.sub_re, h2, Complex.ofReal_re]; norm_num; ring)
      (by rw [Complex.sub_im, h3, Complex.ofReal_im]; norm_num)
  refine ⟨⟨h4.trans_lt (by norm_num), by linarith, by linarith, by rw [h3]; norm_num⟩,
    by linarith, by linarith, ?_⟩
  rw [h5, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- The distance of the outer parallel from the axis of the other component of its edge. -/
theorem norm_stdTube_arg_one_sub (z : Circle) :
    ‖(stdTube ((z : ℂ).arg, 1)).2 - 21 / 5‖ ^ 2 = 5777 / 400 - 328 / 25 * (z : ℂ).re := by
  have h2 := Complex.normSq_eq_norm_sq (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h2
  rw [← Complex.normSq_eq_norm_sq, stdTube_arg, Complex.normSq_apply]
  norm_num
  linear_combination (41 / 20) ^ 2 * h2

omit [T2Space M] in
include h in
/-- A meridian lies in the chart of the node near the slot, or off the support. -/
theorem placeTube_meridian (y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    (∀ z : Circle, placeTube χ y (0, z) ∈ χ (Sum.inr (Sum.inr v)) '' slotRegion k) ∨
      ∀ z : Circle, placeTube χ y (0, z) ∉ slotSupport χ v k := by
  by_cases h0 : y = Sum.inr (Sum.inr (v, k))
  · subst h0
    refine Or.inl fun z => placeTube_node_mem (Circle.norm_coe z).le ?_
    rw [if_pos rfl]
    linarith [(stdTube_zero_coe z).2.2.1]
  by_cases h1 : ends y =
      ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2)
  · refine Or.inl fun z => ?_
    obtain ⟨h2, h3, -, h4⟩ := stdTube_zero_coe z
    exact placeTube_partner_mem h h1 (Circle.norm_coe z).le h2 (by linarith) h4
  · refine Or.inr fun z hz => ?_
    rcases of_placeTube_mem_slotSupport h (Circle.norm_coe z).le hz with ⟨h2, h3⟩ | ⟨h2, -⟩
    · exact slotRot_notMem_windingBox
        (sub_ne_zero.2 fun h4 => h0 (eq_of_endConstituent_eq_of_endSlot_eq h2 h4))
        (stdTube_zero_coe z).1 (windingSupport_subset_windingBox h3)
    · exact h1 h2

omit [T2Space M] in
include h in
/-- The outer parallel of another component off the support. -/
theorem placeTube_parallel_notMem {y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    (h0 : y ≠ Sum.inr (Sum.inr (v, k))) {z : Circle}
    (h1 : 1 / 2 ≤ (z : ℂ).re ∨ endConstituent y ≠ Sum.inr (Sum.inr v))
    (h2 : (z : ℂ).re ≤ 71 / 100 ∨
      ends y ≠ ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2)) :
    placeTube χ y ((z : ℂ).arg, 1) ∉ slotSupport χ v k := by
  intro hz
  rcases of_placeTube_mem_slotSupport h (by simp) hz with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact slotRot_notMem_windingBox
      (sub_ne_zero.2 fun h5 => h0 (eq_of_endConstituent_eq_of_endSlot_eq h3 h5))
      (stdTube_arg_one_mem_stdOverlap (h1.resolve_right fun h5 => h5 h3))
      (windingSupport_subset_windingBox h4)
  · have h5 := h2.resolve_right fun h5 => h5 h3
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    rw [norm_stdTube_arg_one_sub] at h6
    linarith

/-! ### The twisted transports -/

variable {c : ℕ} {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) (e : Fin c ≃ Fin ne × Bool)
  (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
    ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))

include h hT in
/-- **Twisting at a slot.**  Let `τ` be a path transport on the complement of the link with values
in the commutative normal subgroup `B` on the paths near the slot `k` of the node `v`.  For `a` in
`B` there is a transport which agrees with `τ` modulo `B`, differs from it by the factor `a` on the
meridian of the component at this slot, by `a` or its inverse on the parallel of the component at
the other end of the edge, if `τ` lies in `B` there, and not on the other meridians and
parallels. -/
theorem exists_slotTwist [B.Normal] (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
    (τ : PathTransport (L.complementOf Finset.univ) G)
    (hτ : ∀ {x y : L.complementOf Finset.univ} (p : Path x y),
      (∀ t, (p t : M) ∈ χ (Sum.inr (Sum.inr v)) '' slotRegion k) → τ.toFun p ∈ B)
    {a : G} (ha : a ∈ B) :
    ∃ ρ : PathTransport (L.complementOf Finset.univ) G,
      (∀ {x y : L.complementOf Finset.univ} (p : Path x y),
        QuotientGroup.mk' B (ρ.toFun p) = QuotientGroup.mk' B (τ.toFun p)) ∧
      (∀ j, ρ.toFun (circleLoop (T.meridianOf Finset.univ j)) =
        τ.toFun (circleLoop (T.meridianOf Finset.univ j)) *
          if e j = ends (Sum.inr (Sum.inr (v, k))) then a else 1) ∧
      ∀ (j : Fin c) (ℓ : C(Circle, L.complementOf Finset.univ)),
        (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) →
        (e j = ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2) →
          τ.toFun (circleLoop ℓ) ∈ B) →
        ρ.toFun (circleLoop ℓ) = τ.toFun (circleLoop ℓ) *
          if e j = ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2)
          then a ^ (if twist (ends (Sum.inr (Sum.inr (v, k)))).1 then (1 : ℤ) else -1) else 1 := by
  obtain ⟨hS, Φ, hΦ1, hΦc, hΦ⟩ :=
    FiniteTypeFoundations.exists_nodeWinding_compact h v k
  have hcore : ∀ x : L.complementOf Finset.univ, (x : M) ∈
      (range fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))))ᶜ := by
    rintro x ⟨t, ht⟩
    refine (L.mem_complementOf Finset.univ x).1 x.2 (e.symm (ends (Sum.inr (Sum.inr (v, k)))))
      (Finset.mem_univ _) t ?_
    rw [← T.core, hT _ _ t 0 (e.apply_symm_apply _) (by simp)]
    exact ht
  let Ψ : C(L.complementOf Finset.univ, Circle) :=
    ⟨fun x => Φ x, hΦc.comp_continuous continuous_subtype_val hcore⟩
  let w : PathTransport (L.complementOf Finset.univ) G :=
    (PathTransport.winding Ψ).map (zpowersHom G a)
  -- the chart of the node near the slot and the points off the support
  let U : Set (L.complementOf Finset.univ) :=
    {x | (x : M) ∈ χ (Sum.inr (Sum.inr v)) '' slotRegion k}
  let V : Set (L.complementOf Finset.univ) := {x | (x : M) ∈ (slotSupport χ v k)ᶜ}
  have hU : IsOpen U := by
    have h1 := (isOpenEmbedding_domRestrict_of_injOn (isOpen_slotRegion k)
      ((h.1 (Sum.inr (Sum.inr v))).continuousOn.mono fun p hp => hp.1)
      (injOn_slotRegion h v k)).isOpen_range
    rw [Set.range_domRestrict] at h1
    exact h1.preimage continuous_subtype_val
  have hV : IsOpen V := hS.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x =>
    (em ((x : M) ∈ slotSupport χ v k)).imp (fun hx => slotSupport_subset hx) id
  have hwB : ∀ {x y : L.complementOf Finset.univ} (p : Path x y), w.toFun p ∈ B := fun p =>
    B.zpow_mem ha _
  have hwV : ∀ {x y : L.complementOf Finset.univ} (p : Path x y), (∀ t, p t ∈ V) →
      w.toFun p = 1 := fun p hp => by
    show a ^ ((PathTransport.winding Ψ).toFun p).toAdd = 1
    rw [PathTransport.winding_eq_one Ψ p fun t => hΦ1 _ (hp t), toAdd_one, zpow_zero]
  obtain ⟨ρ, hρU, hρV⟩ := exists_twist hB hU hV hUV τ w hτ hwB hwV
  have hρV' : ∀ {x y : L.complementOf Finset.univ} (p : Path x y), (∀ t, p t ∈ V) →
      ρ.toFun p = τ.toFun p * w.toFun p := fun p hp => by rw [hρV p hp, hwV p hp, mul_one]
  have hw : ∀ (ℓ : C(Circle, L.complementOf Finset.univ)) {n : ℤ}, Circle.degree (Ψ.comp ℓ) = n →
      w.toFun (circleLoop ℓ) = a ^ n := fun ℓ n hn => by
    show a ^ ((PathTransport.winding Ψ).toFun (circleLoop ℓ)).toAdd = _
    rw [PathTransport.winding_circleLoop, hn, toAdd_ofAdd]
  refine ⟨ρ, fun {x y} p => ?_, fun j => ?_, fun j ℓ hℓ hτℓ => ?_⟩
  · refine (ρ.map (QuotientGroup.mk' B)).eq_of_forall_nhds (τ.map (QuotientGroup.mk' B))
      (fun x => ?_) p
    rcases (hUV ▸ mem_univ x : x ∈ U ∪ V) with hx | hx
    · refine ⟨U, hU.mem_nhds hx, fun a b q hq => ?_⟩
      have h1 : QuotientGroup.mk' B (w.toFun q) = 1 := (QuotientGroup.eq_one_iff _).2 (hwB q)
      show QuotientGroup.mk' B (ρ.toFun q) = QuotientGroup.mk' B (τ.toFun q)
      rw [hρU q hq, map_mul, h1, mul_one]
    · exact ⟨V, hV.mem_nhds hx, fun a b q hq => congrArg (QuotientGroup.mk' B) (hρV q hq)⟩
  · obtain ⟨y, hy⟩ := ends.surjective (e j)
    have hm : ∀ z : Circle, (T.meridianOf Finset.univ j z : M) = placeTube χ y (0, z) := fun z =>
      hT j y 0 z hy.symm (Circle.norm_coe z).le
    have h1 : ρ.toFun (circleLoop (T.meridianOf Finset.univ j)) =
        τ.toFun (circleLoop (T.meridianOf Finset.univ j)) *
          w.toFun (circleLoop (T.meridianOf Finset.univ j)) := by
      rcases placeTube_meridian h (v := v) (k := k) y with hU' | hV'
      · exact hρU _ fun t => (congrArg (· ∈ _) (hm _)).mpr (hU' _)
      · exact hρV' _ fun t => (congrArg (· ∉ _) (hm _)).mpr (hV' _)
    rw [h1, hw _ (degree_eq_of_meridian_model (endSlot y - k) (twist (ends y).1)
      (endConstituent y = Sum.inr (Sum.inr v)) (y ≠ Sum.inr (Sum.inr (v, k)) ∧
        (ends y).1 = (ends (Sum.inr (Sum.inr (v, k)))).1) _ fun z =>
          (congrArg Φ (hm z)).trans (hΦ y 0 z (Circle.norm_coe z).le))]
    simp only [eq_node_place_iff, ← hy, ends.apply_eq_iff_eq]
    split_ifs <;> simp
  · obtain ⟨y, hy⟩ := ends.surjective (e j)
    have hp : ∀ z : Circle, (ℓ z : M) = placeTube χ y ((z : ℂ).arg, 1) := fun z =>
      (hℓ z).trans (hT j y _ 1 hy.symm (by simp))
    have hre : ∀ z : Circle, (stdTube ((z : ℂ).arg, 1)).2.re = 1 + 41 / 20 * (z : ℂ).re := by
      intro z
      rw [stdTube_arg]
      norm_num
    -- the parts of the parallel
    let E : Path (1 : Circle) 1 := circleLoop (ContinuousMap.id Circle)
    have hE : ∀ {a b : I} {P : Circle → Prop}, a ≤ b → (∀ r, a ≤ r → r ≤ b → P (E r)) →
        ∀ t, P (E.subpath a b t) := fun hab hP => subpath_mem E (W := {z | _}) hab hP
    have hUsub : ∀ {a b : I}, (∀ t, placeTube χ y (((E.subpath a b t : Circle) : ℂ).arg, 1) ∈
        χ (Sum.inr (Sum.inr v)) '' slotRegion k) → ∀ t, (circleLoop ℓ).subpath a b t ∈ U :=
      fun hP t => (congrArg (· ∈ _) (hp _)).mpr (hP t)
    have hVsub : ∀ {a b : I}, (∀ t, placeTube χ y (((E.subpath a b t : Circle) : ℂ).arg, 1) ∉
        slotSupport χ v k) → ∀ t, (circleLoop ℓ).subpath a b t ∈ V :=
      fun hP t => (congrArg (· ∉ _) (hp _)).mpr (hP t)
    have key : ρ.toFun (circleLoop ℓ) = τ.toFun (circleLoop ℓ) * w.toFun (circleLoop ℓ) := by
      by_cases h0 : y = Sum.inr (Sum.inr (v, k))
      · subst h0
        refine hρU _ fun t => (congrArg (· ∈ _) (hp _)).mpr (placeTube_node_mem (by simp) ?_)
        rw [if_pos rfl, hre]
        have h1 := Complex.re_le_norm ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ)
        rw [Circle.norm_coe] at h1
        linarith
      -- the arcs at the tip
      have htip : ∀ {a b : I}, a ≤ b →
          (∀ r : I, a ≤ r → r ≤ b → (r : ℝ) ≤ 1 / 8 ∨ 7 / 8 ≤ (r : ℝ)) →
          (ends y = ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2) →
            ∀ t, (circleLoop ℓ).subpath a b t ∈ U) ∧
          (ends y ≠ ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2) →
            ∀ t, (circleLoop ℓ).subpath a b t ∈ V) := fun hab hr => by
        have h1 := hE (P := fun z => 7 / 10 ≤ (z : ℂ).re) hab fun r h1 h2 =>
          (re_exp_arcs r).1 (hr r h1 h2)
        refine ⟨fun hpar => hUsub fun t => placeTube_partner_mem h hpar (by simp)
          (stdTube_arg_one_mem_stdOverlap (by linarith [h1 t])) (by rw [hre]; linarith [h1 t]) ?_,
          fun hpar => hVsub fun t => placeTube_parallel_notMem h h0 (Or.inl (by linarith [h1 t]))
            (Or.inr hpar)⟩
        refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
        rw [norm_stdTube_arg_one_sub]
        linarith [h1 t]
      -- the rest of the parallel
      let s₁ : I := ⟨1 / 8, by norm_num, by norm_num⟩
      let s₂ : I := ⟨1 / 6, by norm_num, by norm_num⟩
      let s₃ : I := ⟨5 / 6, by norm_num, by norm_num⟩
      let s₄ : I := ⟨7 / 8, by norm_num, by norm_num⟩
      have h12 : s₁ ≤ s₂ := Subtype.mk_le_mk.2 (by norm_num)
      have h23 : s₂ ≤ s₃ := Subtype.mk_le_mk.2 (by norm_num)
      have h34 : s₃ ≤ s₄ := Subtype.mk_le_mk.2 (by norm_num)
      have hmid : ρ.toFun ((circleLoop ℓ).subpath s₁ s₄) = τ.toFun ((circleLoop ℓ).subpath s₁ s₄) ∧
          w.toFun ((circleLoop ℓ).subpath s₁ s₄) = 1 := by
        by_cases hv : endConstituent y = Sum.inr (Sum.inr v)
        · have hgap : ∀ {a b : I}, a ≤ b → (∀ r : I, a ≤ r → r ≤ b → (1 / 8 ≤ (r : ℝ) ∧
              (r : ℝ) ≤ 7 / 8) ∧ ((r : ℝ) ≤ 1 / 6 ∨ 5 / 6 ≤ (r : ℝ))) →
              ∀ t, (circleLoop ℓ).subpath a b t ∈ V := fun hab hr => by
            have h1 := hE (P := fun z => 1 / 2 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 71 / 100) hab
              fun r h1 h2 => ⟨(re_exp_two_pi_mul r.2.1 r.2.2).1 (hr r h1 h2).2,
                (re_exp_arcs r).2 (hr r h1 h2).1.1 (hr r h1 h2).1.2⟩
            exact hVsub fun t => placeTube_parallel_notMem h h0 (Or.inl (h1 t).1) (Or.inl (h1 t).2)
          have hV₁ := hgap h12 fun r h1 h2 => by
            have h3 : (1 / 8 : ℝ) ≤ r := h1
            have h4 : (r : ℝ) ≤ 1 / 6 := h2
            exact ⟨⟨h3, by linarith⟩, Or.inl h4⟩
          have hV₃ := hgap h34 fun r h1 h2 => by
            have h3 : (5 / 6 : ℝ) ≤ r := h1
            have h4 : (r : ℝ) ≤ 7 / 8 := h2
            exact ⟨⟨by linarith, h4⟩, Or.inr h3⟩
          have hre₂ := hE (P := fun z => (z : ℂ).re ≤ 1 / 2) h23 fun r h1 h2 =>
            (re_exp_two_pi_mul r.2.1 r.2.2).2 h1 h2
          have hU₂ : ∀ t, (circleLoop ℓ).subpath s₂ s₃ t ∈ U := hUsub fun t => by
            rcases y with l | d | ⟨v', i⟩
            · simp [endConstituent] at hv
            · simp [endConstituent] at hv
            · obtain rfl : v' = v := by simpa [endConstituent] using hv
              refine placeTube_node_mem (by simp) ?_
              rw [hre]
              split_ifs <;> linarith [hre₂ t]
          have hw₂ : w.toFun ((circleLoop ℓ).subpath s₂ s₃) = 1 := by
            have hn : endSlot y - k ≠ 0 :=
              sub_ne_zero.2 fun h1 => h0 (eq_of_endConstituent_eq_of_endSlot_eq hv h1)
            obtain ⟨f, hf⟩ := exists_coreWinding_comp
              (c := fun z : Circle => slotRot (endSlot y - k) (stdTube ((z : ℂ).arg, 1)))
              ((contDiff_slotRot _).continuous.comp
                (continuous_stdTube_arg continuous_id continuous_const))
              fun z t => slotRot_stdTube_ne_core _ _ t (by simp) one_ne_zero
            have hf1 : ∀ {a b : I}, a ≤ b → (∀ r : I, a ≤ r → r ≤ b → (r : ℝ) ≤ 1 / 6 ∨
                5 / 6 ≤ (r : ℝ)) → (PathTransport.winding (ContinuousMap.id Circle)).toFun
                  ((circleLoop f).subpath a b) = 1 := fun hab hr => by
              have h1 := hE (P := fun z => 1 / 2 ≤ (z : ℂ).re) hab fun r h1 h2 =>
                (re_exp_two_pi_mul r.2.1 r.2.2).1 (hr r h1 h2)
              exact PathTransport.winding_eq_one _ _ fun t => (hf _).trans
                (coreWinding_eq_one_of_notMem_windingBox (slotRot_notMem_windingBox hn
                  (stdTube_arg_one_mem_stdOverlap (h1 t))))
            have hf2 : (PathTransport.winding (ContinuousMap.id Circle)).toFun (circleLoop f) =
                (PathTransport.winding (ContinuousMap.id Circle)).toFun
                  ((circleLoop f).subpath 0 s₂) *
                ((PathTransport.winding (ContinuousMap.id Circle)).toFun
                  ((circleLoop f).subpath s₂ s₃) *
                (PathTransport.winding (ContinuousMap.id Circle)).toFun
                  ((circleLoop f).subpath s₃ 1)) := by
              rw [PathTransport.map_subpath_mul, PathTransport.map_subpath_mul,
                Path.subpath_zero_one, PathTransport.map_cast]
            rw [PathTransport.winding_circleLoop, ContinuousMap.id_comp,
              degree_coreWinding_slotRot_parallel hn f hf, ofAdd_zero,
              hf1 (a := 0) (b := s₂) bot_le fun r _ h => Or.inl h,
              hf1 (a := s₃) (b := 1) le_top fun r h _ => Or.inr h, one_mul, mul_one] at hf2
            show a ^ ((PathTransport.winding Ψ).toFun ((circleLoop ℓ).subpath s₂ s₃)).toAdd = 1
            rw [PathTransport.winding_congr Ψ (ContinuousMap.id Circle) _
              ((circleLoop f).subpath s₂ s₃) fun t => ?_, ← hf2, toAdd_one, zpow_zero]
            refine ((congrArg Φ (hp (E.subpath s₂ s₃ t))).trans (hΦ y _ 1 (by simp))).trans ?_
            rw [if_pos hv, ite_eq_right_iff.2 fun _ => ?_, mul_one]
            · exact (hf _).symm
            · refine coreWinding_eq_one fun hcon => ?_
              have h1 := pow_lt_pow_left₀ hcon.1 (norm_nonneg _) two_ne_zero
              rw [norm_stdFlip_snd_sub_one, norm_stdTube_arg_one_sub] at h1
              linarith [hre₂ t]
          have hsplit : ∀ θ : PathTransport (L.complementOf Finset.univ) G,
              θ.toFun ((circleLoop ℓ).subpath s₁ s₄) = θ.toFun ((circleLoop ℓ).subpath s₁ s₂) *
                θ.toFun ((circleLoop ℓ).subpath s₂ s₃) * θ.toFun ((circleLoop ℓ).subpath s₃ s₄) :=
            fun θ => by rw [θ.map_subpath_mul, θ.map_subpath_mul]
          rw [hsplit ρ, hsplit τ, hsplit w, hρV _ hV₁, hρV _ hV₃, hρU _ hU₂, hwV _ hV₁, hwV _ hV₃,
            hw₂]
          simp
        · have hV' : ∀ t, (circleLoop ℓ).subpath s₁ s₄ t ∈ V := by
            have h1 := hE (P := fun z => (z : ℂ).re ≤ 71 / 100) (h12.trans (h23.trans h34))
              fun r h1 h2 => (re_exp_arcs r).2 h1 h2
            exact hVsub fun t => placeTube_parallel_notMem h h0 (Or.inr hv) (Or.inl (h1 t))
          exact ⟨hρV _ hV', hwV _ hV'⟩
      have h01 : ∀ r : I, 0 ≤ r → r ≤ s₁ → (r : ℝ) ≤ 1 / 8 ∨ 7 / 8 ≤ (r : ℝ) :=
        fun r _ h => Or.inl h
      have h41 : ∀ r : I, s₄ ≤ r → r ≤ 1 → (r : ℝ) ≤ 1 / 8 ∨ 7 / 8 ≤ (r : ℝ) :=
        fun r h _ => Or.inr h
      by_cases hpar :
          ends y = ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2)
      · have hU₀ := (htip bot_le h01).1 hpar
        exact toFun_eq_mul_of_subpath hB hwB (circleLoop ℓ) (hρU _ hU₀) hmid.1 hmid.2
          (hρU _ ((htip le_top h41).1 hpar)) (Or.inr ⟨hτ _ hU₀, hτℓ (hy.symm.trans hpar)⟩)
      · have hV₀ := (htip bot_le h01).2 hpar
        exact toFun_eq_mul_of_subpath hB hwB (circleLoop ℓ) (hρV' _ hV₀) hmid.1 hmid.2
          (hρV' _ ((htip le_top h41).2 hpar)) (Or.inl (hwV _ hV₀))
    rw [key, hw _ (degree_eq_of_parallel_model (endSlot y - k) (twist (ends y).1)
      (endConstituent y = Sum.inr (Sum.inr v)) (y ≠ Sum.inr (Sum.inr (v, k)) ∧
        (ends y).1 = (ends (Sum.inr (Sum.inr (v, k)))).1) _ fun z =>
          (congrArg Φ (hp z)).trans (hΦ y _ 1 (by simp)))]
    congr 1
    by_cases hpar :
        ends y = ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2)
    · rw [if_pos ((ne_and_edge_eq_iff ends _ _).2 hpar), if_pos (hy.symm.trans hpar), hpar]
    · rw [if_neg fun h' => hpar ((ne_and_edge_eq_iff ends _ _).1 h'),
        if_neg fun h' => hpar (hy.trans h'), zpow_zero]

end StatementNotions.NullType

end

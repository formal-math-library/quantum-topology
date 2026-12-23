/-
Straight bands without turning back are normal in suitable parameters.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Interface
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalBandSides
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalReparam.Strips
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalReparam.Word
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Straight.Slab

/-!
# Normal parameters

A straight band all whose meetings with the middle discs run across it, between different edges,
is reparametrised so that near them it is the product of chords with the height.  The word of its
lower side keeps its length.  So it is normal as soon as this word has a letter for each meeting.

## Main results

* `SkeinStructure.Guts.exists_straight_annulus`: the parameters of one annulus.
* `SkeinStructure.Guts.exists_normal_reparam`.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- Parameters with the strips standard give straight crossings. -/
private theorem crossesIn_of_strips {Z : Type*} [TopologicalSpace Z] {f : C(Z × I, X)}
    {e : Z × I ≃ₜ Z × I} {turn : Z → ℝ → Z} {n : ℕ} {d : Fin n → Fin m}
    {c : Fin n → C(I, closedBall (0 : ℂ) 1)}
    {R : Fin m → C(I, closedBall (0 : ℂ) 1) → Prop} (hR : ∀ w, R (d w) (c w))
    {S : Fin n → C(I × I, Z × I)} {δ Λ : ℝ} (hΛ : 0 < Λ) (hδ : 0 < δ)
    (hnear : ∀ w (x u : I), |(x : ℝ) - 1 / 2| ≤ δ →
      f (S w (x, u)) = D.slab (d w) (c w u, ((x : ℝ) - 1 / 2) / Λ))
    (hmid : ∀ p, f p ∈ D.middle ↔ ∃ w, ∃ x u : I, (x : ℝ) = 1 / 2 ∧ S w (x, u) = p)
    (z : Fin n → Z) (hz : ∀ w, turn (z w) 0 = z w) (o : Fin n → I → I)
    (ho : ∀ w, o w = id ∨ o w = σ)
    (hturn : ∀ w, ∃ η > (0 : ℝ), ∀ (t : ℝ) (x u : I), |t| ≤ η → (x : ℝ) = 1 / 2 + Λ * t →
      e (turn (z w) t, u) = S w (o w x, u)) :
    (∀ p, f.comp (e : C(Z × I, Z × I)) p ∈ D.middle ↔ p.1 ∈ range z) ∧
      ∀ v ∈ range z, ∃ (i : Fin m) (q : C(I, closedBall (0 : ℂ) 1)) (sgn ε : ℝ),
        (sgn = 1 ∨ sgn = -1) ∧ 0 < ε ∧ R i q ∧ ∀ t : ℝ, |t| ≤ ε → ∀ s,
          f.comp (e : C(Z × I, Z × I)) (turn v t, s) = D.slab i (q s, sgn * t) := by
  have hhalf : ∀ w (x : I), (x : ℝ) = 1 / 2 → ∀ u, e (z w, u) = S w (x, u) := by
    intro w x hx u
    obtain ⟨η, hη, h⟩ := hturn w
    have hox : o w x = x := by
      rcases ho w with e' | e' <;> rw [e']
      · rfl
      · exact Subtype.ext (by rw [unitInterval.coe_symm_eq, hx]; norm_num)
    have := h 0 x u (by simpa using hη.le) (by simpa using hx)
    rwa [hz, hox] at this
  refine ⟨fun p => ?_, ?_⟩
  · show f (e p) ∈ D.middle ↔ _
    rw [hmid]
    constructor
    · rintro ⟨w, x, u, hx, he⟩
      rw [← hhalf w x hx u] at he
      exact ⟨w, congrArg Prod.fst (e.injective he)⟩
    · rintro ⟨w, hw⟩
      refine ⟨w, ⟨1 / 2, by norm_num, by norm_num⟩, p.2, rfl, ?_⟩
      rw [← hhalf w _ rfl, hw]
  · rintro _ ⟨w, rfl⟩
    obtain ⟨η, hη, h⟩ := hturn w
    obtain ⟨sgn, hsgn, hox⟩ : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∀ x : I,
        (o w x : ℝ) - 1 / 2 = sgn * ((x : ℝ) - 1 / 2) := by
      rcases ho w with e' | e' <;> rw [e']
      · exact ⟨1, Or.inl rfl, fun x => by simp⟩
      · exact ⟨-1, Or.inr rfl, fun x => by rw [unitInterval.coe_symm_eq]; ring⟩
    refine ⟨d w, c w, sgn, min η (min δ (1 / 2) / Λ), hsgn,
      lt_min hη (div_pos (lt_min hδ (by norm_num)) hΛ), hR w, fun t ht s => ?_⟩
    have ht' := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ hΛ] at ht'
    have htΛ : |Λ * t| ≤ δ ∧ |Λ * t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hΛ, mul_comm]
      exact ⟨ht'.trans (min_le_left _ _), ht'.trans (min_le_right _ _)⟩
    obtain ⟨x, hx⟩ : ∃ x : I, (x : ℝ) = 1 / 2 + Λ * t :=
      ⟨⟨_, by linarith [(abs_le.1 htΛ.2).1], by linarith [(abs_le.1 htΛ.2).2]⟩, rfl⟩
    show f (e (turn (z w) t, s)) = _
    rw [h t x s (ht.trans (min_le_left _ _)) hx, hnear, hox, hx]
    · congr 2
      field_simp
      ring
    · rw [hox, hx, abs_mul, add_sub_cancel_left]
      rcases hsgn with e' | e' <;> simpa [e'] using htΛ.1

/-- A homeomorphism of a product with an interval that keeps the lower side moves it by a
homeomorphism. -/
private theorem exists_bottom {Z : Type*} [TopologicalSpace Z] (e : Z × I ≃ₜ Z × I)
    (h0 : ∀ p, (e p).2 = 0 ↔ p.2 = 0) : ∃ φ : Z ≃ₜ Z, ∀ z, e (z, 0) = (φ z, 0) := by
  have hs : ∀ p, (e.symm p).2 = 0 ↔ p.2 = 0 := fun p => by
    rw [← h0, e.apply_symm_apply]
  have h1 : ∀ z, e (z, 0) = ((e (z, 0)).1, 0) := fun z => Prod.ext rfl ((h0 _).2 rfl)
  have h2 : ∀ z, e.symm (z, 0) = ((e.symm (z, 0)).1, 0) := fun z => Prod.ext rfl ((hs _).2 rfl)
  refine ⟨{
    toFun := fun z => (e (z, 0)).1
    invFun := fun z => (e.symm (z, 0)).1
    left_inv := fun z => by
      simp only
      rw [← h1, e.symm_apply_apply]
    right_inv := fun z => by
      simp only
      rw [← h2, e.apply_symm_apply]
    continuous_toFun := continuous_fst.comp (e.continuous.comp (Continuous.prodMk_left 0))
    continuous_invFun := continuous_fst.comp
      (e.symm.continuous.comp (Continuous.prodMk_left 0)) }, h1⟩

/-- The crossings counted on the lower side. -/
private theorem ncard_bottom {Z : Type*} [TopologicalSpace Z] {f : C(Z × I, X)}
    {e : Z × I ≃ₜ Z × I} {φ : Z ≃ₜ Z} (hφ : ∀ z, e (z, 0) = (φ z, 0)) {T : Set Z}
    (hmid : ∀ p, f (e p) ∈ D.middle ↔ p.1 ∈ T) :
    {w | f (w, 0) ∈ D.middle}.ncard = T.ncard := by
  rw [← Set.ncard_image_of_injective T φ.injective]
  congr 1
  ext w
  obtain ⟨z, rfl⟩ := φ.surjective w
  rw [φ.injective.mem_set_image, mem_ofPred_eq, ← hφ]
  exact hmid (z, 0)

variable [T2Space X] {T : Set X}

omit [T2Space X] in
/-- The chords of the strips join different edges. -/
private theorem notMem_component_edges
    (hedge : ∀ i (z z' : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → ‖(z' : ℂ)‖ = 1 → z ≠ z' →
      D.slab i (z', 0) ∈ connectedComponentIn (T ∩ D.middle) (D.slab i (z, 0)) →
      z' ∉ connectedComponentIn (D.edges i) z)
    {i : Fin m} {c : C(I, closedBall (0 : ℂ) 1)} (hc : IsEmbedding c)
    (hn : ∀ u, ‖(c u : ℂ)‖ = 1 ↔ u = 0 ∨ u = 1) (hT : ∀ u, D.slab i (c u, 0) ∈ T) :
    c 1 ∉ connectedComponentIn (D.edges i) (c 0) := by
  refine hedge i (c 0) (c 1) ((hn 0).2 (Or.inl rfl)) ((hn 1).2 (Or.inr rfl))
    (fun h => zero_ne_one (hc.injective h)) ?_
  exact (isPreconnected_range ((D.isOpenEmbedding_slab i).continuous.comp
    (c.continuous.prodMk continuous_const))).subset_connectedComponentIn (mem_range_self 0)
    (range_subset_iff.2 fun u =>
      (⟨hT u, DiscSystem.slab_mem_middle_iff.2 rfl⟩ : D.slab i (c u, 0) ∈ T ∩ D.middle))
    (mem_range_self 1)

/-- **A straight annulus with spanning arcs only, in parameters in which it crosses straight.**
The word of its lower circle keeps its length. -/
theorem exists_straight_annulus (hS : D.IsStraight T)
    (f : C(Circle × I, X)) (hf : IsEmbedding f) {R : Set X} (hR : IsClosed R)
    (hd : Disjoint (range f) R) (hsub : range f ⊆ T) (hcov : T ⊆ range f ∪ R)
    (hP : ∀ p, f p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hbd : ∀ p, f p ∈ TopManifold.boundary 3 X ↔ p.2 = 0 ∨ p.2 = 1)
    (hspan : ∀ p, f p ∈ D.middle → ∀ e : I, (e = 0 ∨ e = 1) →
      ∃ p' ∈ connectedComponentIn (f ⁻¹' D.middle) p, p'.2 = e)
    (hword : ∀ u : Circle, f (u, 0) ∉ D.middle → ∀ (x : X) (δ : Path x x),
      (∀ t : I, δ t = f (u * Circle.exp (2 * Real.pi * (t : ℝ)), 0)) →
      (D.word δ).toWord.length = {w | f (w, 0) ∈ D.middle}.ncard) :
    ∃ (e : Circle × I ≃ₜ Circle × I) (Z : Set Circle), (∀ p, (e p).2 = 0 ↔ p.2 = 0) ∧
      (∀ p, (e p).2 = 1 ↔ p.2 = 1) ∧ Z.Finite ∧
      (∀ p, f.comp (e : C(Circle × I, Circle × I)) p ∈ D.middle ↔ p.1 ∈ Z) ∧
      (∀ v ∈ Z, ∃ (i : Fin m) (q : C(I, closedBall (0 : ℂ) 1)) (sgn ε : ℝ),
        (sgn = 1 ∨ sgn = -1) ∧ 0 < ε ∧ (IsEmbedding q ∧ (∀ u, ‖(q u : ℂ)‖ = 1 ↔ u = 0 ∨ u = 1) ∧
          q 0 ∈ D.edges i ∧ q 1 ∈ D.edges i ∧ ∀ u, D.slab i (q u, 0) ∈ T) ∧
        ∀ t : ℝ, |t| ≤ ε → ∀ s, f.comp (e : C(Circle × I, Circle × I)) (v * Circle.exp t, s) =
          D.slab i (q s, sgn * t)) ∧
      ∀ z ∉ Z, ∀ (x : X) (δ : Path x x),
        (∀ t : I, δ t = f.comp (e : C(Circle × I, Circle × I))
          (z * Circle.exp (2 * π * (t : ℝ)), 0)) → (D.word δ).toWord.length = Z.ncard := by
  obtain ⟨n, d, c, hc, hstrip⟩ :=
    hS.exists_strips f hf hR hd hsub hcov hP (fun p _ => (hbd p).1) hspan
  obtain ⟨Λ, hΛ, hΛn⟩ : ∃ Λ : ℝ, 0 < Λ ∧ (0 < n → Λ = ((n * 2 : ℕ) : ℝ) / (2 * π)) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact ⟨1, one_pos, fun h' => by omega⟩
    · exact ⟨_, div_pos (Nat.cast_pos.2 (by omega)) Real.two_pi_pos, fun _ => rfl⟩
  obtain ⟨S, δ, hδ, hemb, hSd, hlev, hopen, -, hnear, hmid⟩ := hstrip Λ hΛ
  obtain ⟨e, z, o, ho, he0, he1, hturn⟩ : ∃ (e : Circle × I ≃ₜ Circle × I) (z : Fin n → Circle)
      (o : Fin n → I → I), (∀ w, o w = id ∨ o w = σ) ∧ (∀ p, (e p).2 = 0 ↔ p.2 = 0) ∧
      (∀ p, (e p).2 = 1 ↔ p.2 = 1) ∧ ∀ w, ∀ (t : ℝ) (x u : I), (x : ℝ) = 1 / 2 + Λ * t →
        e (z w * Circle.exp t, u) = S w (o w x, u) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Homeomorph.refl _, Fin.elim0, Fin.elim0, fun w => w.elim0, fun p => Iff.rfl,
        fun p => Iff.rfl, fun w => w.elim0⟩
    obtain ⟨Φ, k, o, ho, -, h0, h1, hΦ⟩ := exists_fibred_annulus hn S hemb hSd hlev hopen
    refine ⟨Φ, fun w => sector (n * 2) ((k w : ℝ) + 1 / 2), o, ho, h0, h1, fun w t x u hx => ?_⟩
    rw [← hΦ, sector_mul_exp (by omega), hx, hΛn hn]
    congr 2
    congr 1
    ring
  obtain ⟨φ, hφ⟩ := exists_bottom e he0
  have hcross := crossesIn_of_strips (turn := fun z t => z * Circle.exp t) (e := e)
    (R := fun i q => IsEmbedding q ∧ (∀ u, ‖(q u : ℂ)‖ = 1 ↔ u = 0 ∨ u = 1) ∧
      q 0 ∈ D.edges i ∧ q 1 ∈ D.edges i ∧ ∀ u, D.slab i (q u, 0) ∈ T) hc hΛ hδ hnear hmid z
    (fun w => by simp) o ho fun w => ⟨1, one_pos, fun t x u _ hx => hturn w t x u hx⟩
  refine ⟨e, range z, he0, he1, finite_range z, hcross.1, hcross.2, fun v hv x γ hγ => ?_⟩
  rw [← ncard_bottom hφ hcross.1]
  have hφv : f (φ v, 0) ∉ D.middle := fun hm => hv ((hcross.1 (v, 0)).1 (by
    show f (e (v, 0)) ∈ D.middle
    rwa [hφ]))
  refine DiscSystem.length_word_loop (D := D) (f.comp ⟨fun w => (w, 0), Continuous.prodMk_left 0⟩)
    φ v (fun x δ hδ => hword (φ v) hφv x δ hδ) γ fun t => ?_
  show γ t = f (φ _, 0)
  rw [hγ t, ← hφ]
  rfl

/-- A straight annulus in normal parameters. -/
private theorem exists_normal_annulus (hS : D.IsStraight T)
    (hedge : ∀ i (z z' : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → ‖(z' : ℂ)‖ = 1 → z ≠ z' →
      D.slab i (z', 0) ∈ connectedComponentIn (T ∩ D.middle) (D.slab i (z, 0)) →
      z' ∉ connectedComponentIn (D.edges i) z)
    (f : C(Circle × I, X)) (hf : IsEmbedding f) {R : Set X} (hR : IsClosed R)
    (hd : Disjoint (range f) R) (hsub : range f ⊆ T) (hcov : T ⊆ range f ∪ R)
    (hP : ∀ p, f p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hbd : ∀ p, f p ∈ TopManifold.boundary 3 X ↔ p.2 = 0 ∨ p.2 = 1)
    (hspan : ∀ p, f p ∈ D.middle → ∀ e : I, (e = 0 ∨ e = 1) →
      ∃ p' ∈ connectedComponentIn (f ⁻¹' D.middle) p, p'.2 = e)
    (hword : ∀ u : Circle, f (u, 0) ∉ D.middle → ∀ (x : X) (δ : Path x x),
      (∀ t : I, δ t = f (u * Circle.exp (2 * Real.pi * (t : ℝ)), 0)) →
      (D.word δ).toWord.length = {w | f (w, 0) ∈ D.middle}.ncard) :
    ∃ e : Circle × I ≃ₜ Circle × I, (∀ p, (e p).2 = 0 ↔ p.2 = 0) ∧
      (∀ p, (e p).2 = 1 ↔ p.2 = 1) ∧
      IsNormalAnnulus D (f.comp (e : C(Circle × I, Circle × I))) := by
  obtain ⟨e, Z, he0, he1, hZ, hmid, hcross, hword'⟩ :=
    exists_straight_annulus hS f hf hR hd hsub hcov hP hbd hspan hword
  refine ⟨e, he0, he1, Z, hZ, ⟨hmid, fun v hv => ?_⟩, hword'⟩
  obtain ⟨i, q, sgn, ε, hsgn, hε, ⟨hq, hn, -, -, hT⟩, heq⟩ := hcross v hv
  exact ⟨i, q, sgn, ε, hsgn, hε, notMem_component_edges hedge hq hn hT, heq⟩

/-- A straight square in normal parameters. -/
private theorem exists_normal_square (hS : D.IsStraight T)
    (hedge : ∀ i (z z' : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → ‖(z' : ℂ)‖ = 1 → z ≠ z' →
      D.slab i (z', 0) ∈ connectedComponentIn (T ∩ D.middle) (D.slab i (z, 0)) →
      z' ∉ connectedComponentIn (D.edges i) z)
    (f : C(I × I, X)) (hf : IsEmbedding f) {R : Set X} (hR : IsClosed R)
    (hd : Disjoint (range f) R) (hsub : range f ⊆ T) (hcov : T ⊆ range f ∪ R)
    (hP : ∀ p, f p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hbd : ∀ p, f p ∈ TopManifold.boundary 3 X ↔ (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1)
    (hpar : ∀ p : I × I, (p.1 = 0 ∨ p.1 = 1) → f p ∈ parabolic P)
    (hvert : ∀ p : I × I, (p.1 = 0 ∨ p.1 = 1) → f p ∉ D.middle)
    (hspan : ∀ p, f p ∈ D.middle → ∀ e : I, (e = 0 ∨ e = 1) →
      ∃ p' ∈ connectedComponentIn (f ⁻¹' D.middle) p, p'.2 = e)
    (hword : ∀ (x y : X) (δ : Path x y), (∀ t, δ t = f (t, 0)) →
      (D.word δ).toWord.length = {w | f (w, 0) ∈ D.middle}.ncard) :
    ∃ e : I × I ≃ₜ I × I, (∀ p, (e p).2 = 0 ↔ p.2 = 0) ∧ (∀ p, (e p).2 = 1 ↔ p.2 = 1) ∧
      (∀ p, ((e p).1 = 0 ∨ (e p).1 = 1) ↔ (p.1 = 0 ∨ p.1 = 1)) ∧
      IsNormalSquare D (f.comp (e : C(I × I, I × I))) := by
  obtain ⟨n, d, c, hc, hstrip⟩ := hS.exists_strips f hf hR hd hsub hcov hP
    (fun p hm hb => ((hbd p).1 hb).resolve_left fun h => hvert p h hm) hspan
  obtain ⟨S, δ, hδ, hemb, hSd, hlev, hopen, hslab, hnear, hmid⟩ :=
    hstrip ((2 * n + 1 : ℕ) : ℝ) (by positivity)
  have hoff : ∀ w p, (S w p).1 ≠ 0 ∧ (S w p).1 ≠ 1 := by
    intro w p
    rw [← not_or]
    intro h
    obtain ⟨t, ht⟩ := hslab w p
    have hp : p.2 = 0 ∨ p.2 = 1 := by
      have hm := (hbd _).2 (Or.inl h)
      rw [ht, D.slab_mem_boundary_iff] at hm
      exact ((hc w).2.1 _).1 hm
    have hPm := (hP _).2 (hp.imp ((hlev w p).1).2 ((hlev w p).2).2)
    have hpm := hpar _ h
    rw [ht] at hPm hpm
    obtain ⟨hn, him⟩ := DiscSystem.mem_edgeEnds_of_slab_mem hPm hpm
    exact hS.notMem_corner _ _ hn him ((hc w).2.2.2.2 _)
  obtain ⟨e, j, o, ho, hj, he0, he1, hev, he⟩ := exists_fibred_square S hemb hSd hlev hoff hopen
  set L : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hL
  have hL0 : 0 < L := by positivity
  have hjL : ∀ w, (j w : ℝ) + 1 ≤ L := fun w => by rw [hL]; exact_mod_cast hj w
  let z : Fin n → I := fun w => ⟨((j w : ℝ) + 1 / 2) / L, by positivity,
    (div_le_one hL0).2 (by linarith [hjL w])⟩
  have hturn : ∀ w, ∃ η > (0 : ℝ), ∀ (t : ℝ) (x u : I), |t| ≤ η → (x : ℝ) = 1 / 2 + L * t →
      e (projIcc 0 1 zero_le_one ((z w : ℝ) + t), u) = S w (o w x, u) := by
    refine fun w => ⟨1, one_pos, fun t x u _ hx => he w x u _ ?_⟩
    have hmem : (z w : ℝ) + t = ((j w : ℝ) + x) / L := by
      rw [hx]
      show ((j w : ℝ) + 1 / 2) / L + t = _
      field_simp
      ring
    rw [projIcc_of_mem]
    · exact hmem
    · rw [hmem]
      exact ⟨div_nonneg (by linarith [x.2.1, (Nat.cast_nonneg (j w) : (0 : ℝ) ≤ _)]) hL0.le,
        (div_le_one hL0).2 (by linarith [x.2.2, hjL w])⟩
  obtain ⟨φ, hφ⟩ := exists_bottom e he0
  have hcross := crossesIn_of_strips (e := e)
    (turn := fun (z : I) t => projIcc 0 1 zero_le_one ((z : ℝ) + t))
    (R := fun i q => q 1 ∉ connectedComponentIn (D.edges i) (q 0))
    (fun w => notMem_component_edges hedge (hc w).1 (hc w).2.1 (hc w).2.2.2.2) hL0 hδ hnear hmid z
    (fun w => by rw [add_zero]; exact projIcc_val _ _) o ho hturn
  refine ⟨e, he0, he1, hev, range z, finite_range z, ?_, ?_, hcross, fun x y γ hγ => ?_⟩
  · exact fun h => hvert (e (0, 0)) ((hev _).2 (Or.inl rfl)) ((hcross.1 (0, 0)).2 h)
  · exact fun h => hvert (e (1, 0)) ((hev _).2 (Or.inr rfl)) ((hcross.1 (1, 0)).2 h)
  rw [← ncard_bottom hφ hcross.1]
  have hends : (φ 0 = 0 ∧ φ 1 = 1) ∨ (φ 0 = 1 ∧ φ 1 = 0) := by
    have h : ∀ x : I, (x = 0 ∨ x = 1) → φ x = 0 ∨ φ x = 1 := fun x hx => by
      have := (hev (x, 0)).2 hx
      rwa [hφ] at this
    have hne : φ 0 ≠ φ 1 := φ.injective.ne zero_ne_one
    rcases h 0 (Or.inl rfl) with a | a <;> rcases h 1 (Or.inr rfl) with b | b
    exacts [absurd (a.trans b.symm) hne, Or.inl ⟨a, b⟩, Or.inr ⟨a, b⟩,
      absurd (a.trans b.symm) hne]
  refine DiscSystem.length_word_path (D := D) (f.comp ⟨fun w => (w, 0), Continuous.prodMk_left 0⟩)
    (φ : C(I, I)) hends (fun x y δ hδ => hword x y δ hδ) γ fun t => ?_
  show γ t = f (φ t, 0)
  rw [hγ t, ← hφ]
  rfl

/-- **Straight bands with essential arcs only and no turning back are normal in suitable
parameters.** -/
theorem exists_normal_reparam (D : DiscSystem P m) {k l : ℕ}
    {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)} (H : IsBandFamily P a q)
    (hS : D.IsStraight (bandUnion a q))
    (hvert : ∀ j (p : I × I), (p.1 = 0 ∨ p.1 = 1) → q j p ∉ D.middle)
    (hspanA : ∀ i (p : Circle × I), a i p ∈ D.middle → ∀ e : I, (e = 0 ∨ e = 1) →
      ∃ p' ∈ connectedComponentIn ((a i) ⁻¹' D.middle) p, p'.2 = e)
    (hspanQ : ∀ j (p : I × I), q j p ∈ D.middle → ∀ e : I, (e = 0 ∨ e = 1) →
      ∃ p' ∈ connectedComponentIn ((q j) ⁻¹' D.middle) p, p'.2 = e)
    (hedge : ∀ i (z z' : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → ‖(z' : ℂ)‖ = 1 → z ≠ z' →
      D.slab i (z', 0) ∈ connectedComponentIn (bandUnion a q ∩ D.middle) (D.slab i (z, 0)) →
      z' ∉ connectedComponentIn (D.edges i) z)
    (hwordA : ∀ i (u : Circle), a i (u, 0) ∉ D.middle → ∀ (x : X) (δ : Path x x),
      (∀ t : I, δ t = a i (u * Circle.exp (2 * Real.pi * (t : ℝ)), 0)) →
      (D.word δ).toWord.length = {w | a i (w, 0) ∈ D.middle}.ncard)
    (hwordQ : ∀ j (x y : X) (δ : Path x y), (∀ t, δ t = q j (t, 0)) →
      (D.word δ).toWord.length = {w | q j (w, 0) ∈ D.middle}.ncard) :
    ∃ (a' : Fin k → C(Circle × I, X)) (q' : Fin l → C(I × I, X)), IsBandFamily P a' q' ∧
      (∀ i, range (a' i) = range (a i) ∧ IsNormalAnnulus D (a' i)) ∧
      ∀ j, range (q' j) = range (q j) ∧ IsNormalSquare D (q' j) := by
  have hA : ∀ i, ∃ e : Circle × I ≃ₜ Circle × I, (∀ p, (e p).2 = 0 ↔ p.2 = 0) ∧
      (∀ p, (e p).2 = 1 ↔ p.2 = 1) ∧
      IsNormalAnnulus D ((a i).comp (e : C(Circle × I, Circle × I))) := fun i => by
    obtain ⟨R, hR, hd, hsub, hcov⟩ := H.exists_rest (.inl i)
    exact exists_normal_annulus hS hedge (a i) (H.annulus i).1 hR hd hsub hcov (H.annulus i).2.2
      (H.annulus_boundary i) (hspanA i) (hwordA i)
  have hQ : ∀ j, ∃ e : I × I ≃ₜ I × I, (∀ p, (e p).2 = 0 ↔ p.2 = 0) ∧
      (∀ p, (e p).2 = 1 ↔ p.2 = 1) ∧
      (∀ p, ((e p).1 = 0 ∨ (e p).1 = 1) ↔ (p.1 = 0 ∨ p.1 = 1)) ∧
      IsNormalSquare D ((q j).comp (e : C(I × I, I × I))) := fun j => by
    obtain ⟨R, hR, hd, hsub, hcov⟩ := H.exists_rest (.inr j)
    exact exists_normal_square hS hedge (q j) (H.square j).1 hR hd hsub hcov (H.square j).2.2
      (H.square_boundary j) (fun p hp => H.vertical_mem_parabolic j hp) (hvert j) (hspanQ j)
      (hwordQ j)
  choose eA hA0 hA1 hAn using hA
  choose eQ hQ0 hQ1 hQv hQn using hQ
  have hrA : ∀ i, range ((a i).comp (eA i : C(Circle × I, Circle × I))) = range (a i) := fun i =>
    (eA i).surjective.range_comp _
  have hrQ : ∀ j, range ((q j).comp (eQ j : C(I × I, I × I))) = range (q j) := fun j =>
    (eQ j).surjective.range_comp _
  refine ⟨fun i => (a i).comp (eA i : C(Circle × I, Circle × I)),
    fun j => (q j).comp (eQ j : C(I × I, I × I)),
    ⟨fun i => ⟨(H.annulus i).1.comp (eA i).isEmbedding, ?_, fun p => ?_⟩,
    fun j => ⟨(H.square j).1.comp (eQ j).isEmbedding, ?_, fun p => ?_⟩, fun j p hp hpq => ?_, ?_⟩,
    fun i => ⟨hrA i, hAn i⟩, fun j => ⟨hrQ j, hQn j⟩⟩
  · rw [hrA]
    exact (H.annulus i).2.1
  · exact ((H.annulus i).2.2 _).trans (or_congr (hA0 i p) (hA1 i p))
  · rw [hrQ]
    exact (H.square j).2.1
  · exact ((H.square j).2.2 _).trans (or_congr (hQ0 j p) (hQ1 j p))
  · exact (hQv j p).1 (H.corner j (eQ j p) hp hpq)
  · intro o o' ho
    have := H.disjoint ho
    cases o <;> cases o' <;> simpa [hrA, hrQ] using this

end SkeinStructure.Guts

end

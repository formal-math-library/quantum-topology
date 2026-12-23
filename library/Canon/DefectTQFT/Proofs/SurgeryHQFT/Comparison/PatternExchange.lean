import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Replacement
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Side

/-!
# The exchange of a pattern

The facets of a simplex on five vertices that miss the vertices of a proper nonempty set `P` and
the remaining facets are two balls with one boundary.  Lowering all the coordinates in `P` by the
least of them, the others raised evenly, maps the second ball bijectively to the first, fixed on
the boundary.  So in a glued system without free faces a pattern on `P` gives way to tetrahedra on
the other facets.

## Main definitions

* `DefectTQFT.TetraSystem.IsPatternExchange`: a system after such an exchange.
* `DefectTQFT.TetraSystem.IsOuterFace`, `DefectTQFT.TetraSystem.patternFace`: the faces that the
  exchange keeps and the faces that they take over.

## Main results

* `DefectTQFT.TetraSystem.IsPattern.exists_patternExchange`: the exchange of any pattern.
* `DefectTQFT.TetraSystem.IsPatternExchange.isOriented`: it keeps the orientation.
* `DefectTQFT.TetraSystem.IsPatternExchange.exists_isSide`: the two sides with one family of
  degrees.
-/

open Function Set Topology AlgebraicTopology
open scoped Manifold ContDiff

universe w'

noncomputable section

namespace DefectTQFT

open TetraSystem SurgeryHQFT
open ModelBall (point)

namespace ModelBall

/-- **The flattening of the simplex on five vertices on the facets that miss `P`**: the identity
there, and a bijection of the other facets onto them that keeps their interior inside. -/
theorem exists_flatten {P : Finset (Fin 5)} (hP : P.Nonempty) (hP' : Pᶜ.Nonempty) :
    ∃ f : C(stdSimplex ℝ (Fin 5), stdSimplex ℝ (Fin 5)),
      (∀ x, ∃ p ∈ P, f x p = 0) ∧ (∀ x, (∃ p ∈ P, x p = 0) → f x = x) ∧
      (∀ x x', (∃ q ∉ P, x q = 0) → (∃ q ∉ P, x' q = 0) → f x = f x' → x = x') ∧
      (∀ z, (∃ p ∈ P, z p = 0) → ∃ x, (∃ q ∉ P, x q = 0) ∧ f x = z) ∧
      ∀ x, (∀ p ∈ P, 0 < x p) → ∀ q ∉ P, 0 < f x q := by
  classical
  have hn : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hm : (0 : ℝ) < Pᶜ.card := by exact_mod_cast hP'.card_pos
  obtain ⟨r, hr, hrm⟩ : ∃ r : ℝ, 0 < r ∧ (Pᶜ.card : ℝ) * r = P.card :=
    ⟨P.card / Pᶜ.card, div_pos hn hm, mul_div_cancel₀ _ hm.ne'⟩
  let t : stdSimplex ℝ (Fin 5) → ℝ := fun x => P.inf' hP fun p => x p
  have ht : Continuous t := Continuous.finset_inf'_apply hP fun p _ =>
    (continuous_apply p).comp continuous_subtype_val
  have ht0 : ∀ x, 0 ≤ t x := fun x => Finset.le_inf' _ _ fun p _ => x.2.1 p
  have htle : ∀ x, ∀ p ∈ P, t x ≤ x p := fun x p hp => Finset.inf'_le _ hp
  have htmem : ∀ x, ∃ p ∈ P, t x = x p := fun x => Finset.exists_mem_eq_inf' _ _
  let e : Fin 5 → ℝ := fun i => if i ∈ P then 1 else -r
  have heP : ∀ {p}, p ∈ P → e p = 1 := fun hp => if_pos hp
  have heQ : ∀ {q}, q ∉ P → e q = -r := fun hq => if_neg hq
  have he : ∑ i, e i = 0 := by
    rw [← Finset.sum_add_sum_compl P e, Finset.sum_congr rfl fun p hp => heP hp,
      Finset.sum_congr rfl fun q hq => heQ (Finset.mem_compl.1 hq)]
    simp [hrm]
  let f : stdSimplex ℝ (Fin 5) → stdSimplex ℝ (Fin 5) := fun x =>
    ⟨fun i => x i - t x * e i, fun i => by
      show 0 ≤ x i - t x * e i
      by_cases hi : i ∈ P
      · rw [heP hi, mul_one]
        exact sub_nonneg.2 (htle x i hi)
      · rw [heQ hi]
        nlinarith [ht0 x, x.2.1 i, show 0 ≤ x i from x.2.1 i], by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, he, mul_zero, sub_zero]
      exact x.2.2⟩
  have hf : ∀ x i, f x i = x i - t x * e i := fun _ _ => rfl
  refine ⟨⟨f, Continuous.subtype_mk (continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).sub (ht.mul continuous_const)) _⟩,
    fun x => ?_, fun x ⟨p, hp, hx⟩ => ?_, fun x x' ⟨q, hq, hx⟩ ⟨q', hq', hx'⟩ h => ?_,
    fun z hz => ?_, fun x hx q hq => ?_⟩
  · obtain ⟨p, hp, e₁⟩ := htmem x
    exact ⟨p, hp, (hf x p).trans (by rw [heP hp, mul_one, e₁, sub_self])⟩
  · have h0 : t x = 0 := le_antisymm (hx ▸ htle x p hp) (ht0 x)
    exact stdSimplex.ext (funext fun i => (hf x i).trans (by rw [h0, zero_mul, sub_zero]))
  · have hi : ∀ i, x i - t x * e i = x' i - t x' * e i := fun i =>
      (hf x i).symm.trans ((congrArg (fun y : stdSimplex ℝ (Fin 5) => y i) h).trans (hf x' i))
    have h₁ := hi q
    have h₂ := hi q'
    rw [heQ hq, hx] at h₁
    rw [heQ hq', hx'] at h₂
    have htt : t x = t x' := by
      nlinarith [show 0 ≤ x' q from x'.2.1 q, show 0 ≤ x q' from x.2.1 q']
    exact stdSimplex.ext (funext fun i => by simpa [htt] using hi i)
  · obtain ⟨q₀, hq₀, hmin⟩ := Finset.exists_min_image Pᶜ (fun q => z q) hP'
    set s : ℝ := z q₀ / r with hs
    have hs0 : 0 ≤ s := div_nonneg (z.2.1 q₀) hr.le
    have hsr : s * r = z q₀ := div_mul_cancel₀ _ hr.ne'
    let x : stdSimplex ℝ (Fin 5) :=
      ⟨fun i => z i + s * e i, fun i => by
        show 0 ≤ z i + s * e i
        have := show 0 ≤ z i from z.2.1 i
        by_cases hi : i ∈ P
        · rw [heP hi]
          linarith
        · rw [heQ hi]
          linarith [hmin i (Finset.mem_compl.2 hi)], by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, he, mul_zero, add_zero]
        exact z.2.2⟩
    have hx : ∀ i, x i = z i + s * e i := fun _ => rfl
    refine ⟨x, ⟨q₀, Finset.mem_compl.1 hq₀, ?_⟩, stdSimplex.ext (funext fun i => ?_)⟩
    · rw [hx, heQ (Finset.mem_compl.1 hq₀)]
      linarith
    · obtain ⟨p, hp, hzp⟩ := hz
      obtain ⟨p', hp', htx⟩ := htmem x
      have hts : t x = s := le_antisymm ((htle x p hp).trans_eq (by rw [hx, heP hp, hzp]; ring))
        (by rw [htx, hx, heP hp']; linarith [show 0 ≤ z p' from z.2.1 p'])
      show f x i = z i
      rw [hf, hts, hx]
      ring
  · show 0 < f x q
    obtain ⟨p, hp, htx⟩ := htmem x
    rw [hf, heQ hq]
    have := mul_pos (htx ▸ hx p hp : 0 < t x) hr
    linarith [show 0 ≤ x q from x.2.1 q]

/-- A vertex of a facet. -/
theorem point_vertex {p a : Fin 5} (ha : a ≠ p) :
    point p (stdSimplex.vertex (place p a)) = stdSimplex.vertex a := by
  rw [point, stdSimplex.map_vertex, succAbove_place ha]

/-- A point with a coordinate zero in `P` lies on one of the facets that miss `P`. -/
theorem exists_point_eq {P : Finset (Fin 5)} {x : stdSimplex ℝ (Fin 5)} (hx : ∃ p ∈ P, x p = 0) :
    ∃ p ∈ P, ∃ y, point p y = x := by
  obtain ⟨p, hp, h0⟩ := hx
  obtain ⟨y, hy⟩ := stdSimplex.exists_map_succAbove_eq p x h0
  exact ⟨p, hp, y, hy⟩

end ModelBall

namespace TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W} {Z : Type}

/-- `T'` is `T` with the tetrahedra `old p`, `p ∈ P`, exchanged for `new q`, `q ∉ P`: both sides
are carried by one map of the simplex on five vertices, have opposite signs, and over their inner
part, where none of the coordinates of the other side vanishes, they meet no further tetrahedron. -/
structure IsPatternExchange (c : Fin 5 → stdSimplex ℝ (Fin 4) → Z) (F : Z → W) (inner : Set Z)
    (T T' : TetraSystem W B) (P : Finset (Fin 5)) (old : Fin 5 → Fin T.card)
    (new : Fin 5 → Fin T'.card) (outside : Fin T.card → Fin T'.card) : Prop
    extends IsReplacement c F T T' P old new outside where
  /-- The new system is glued. -/
  isGlued : T'.IsGlued
  /-- The signs outside stay. -/
  positive_outside : ∀ t, t ∉ old '' ↑P → T'.positive (outside t) = T.positive t
  /-- The two sides have opposite signs. -/
  exists_sign : ∃ σ : Bool, (∀ p ∈ P, T.positive (old p) = xor σ (decide (Even (p : ℕ)))) ∧
    ∀ q ∉ P, T'.positive (new q) = xor (!σ) (decide (Even (q : ℕ)))
  /-- The map of the simplex on five vertices. -/
  exists_carrier : ∃ u : C(stdSimplex ℝ (Fin 5), W), ∀ p y, F (c p y) = u (point p y)
  /-- Equal points of the first side have equal coordinates. -/
  point_eq_old : ∀ {p q}, p ∈ P → q ∈ P → ∀ {y y'}, c p y = c q y' → point p y = point q y'
  /-- The inner part on the first side. -/
  old_mem_inner_iff : ∀ p ∈ P, ∀ y, c p y ∈ inner ↔ ∀ q ∉ P, 0 < point p y q
  /-- The inner part on the second side. -/
  new_mem_inner_iff : ∀ q ∉ P, ∀ y, c q y ∈ inner ↔ ∀ p ∈ P, 0 < point q y p
  /-- The inner part is embedded. -/
  injective_inner : ∀ x y : Z, x ∈ inner → F x = F y → x = y
  /-- The tetrahedra that stay keep off it in the first system. -/
  off_inner_old : ∀ x ∈ inner, ∀ t, t ∉ old '' ↑P → ∀ y, T.cell t y ≠ F x
  /-- So do those that stay in the second system. -/
  off_inner_new : ∀ x ∈ inner, ∀ t, t ∉ new '' ↑Pᶜ → ∀ y, T'.cell t y ≠ F x

namespace IsPatternExchange

variable {c : Fin 5 → stdSimplex ℝ (Fin 4) → Z} {F : Z → W} {inner : Set Z}
  {T T' : TetraSystem W B} {P : Finset (Fin 5)} {old : Fin 5 → Fin T.card}
  {new : Fin 5 → Fin T'.card} {outside : Fin T.card → Fin T'.card}
  (h : IsPatternExchange c F inner T T' P old new outside)

include h in
/-- The middles of edges of the first side in the inner part. -/
theorem middle_old {p a b : Fin 5} (hp : p ∈ P) (ha : a ≠ p) (hb : b ≠ p) (hab : a ≠ b) :
    c p (edgeMiddle (place p a) (place p b)) ∈ inner ↔ Pᶜ ⊆ {a, b} := by
  rw [h.old_mem_inner_iff p hp, ModelBall.point_edgeMiddle ha hb]
  simp only [edgeMiddle_apply hab, Finset.subset_iff, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_singleton]
  exact forall₂_congr fun q _ => by split <;> simp [*]

include h in
/-- The middles of edges of the second side in the inner part. -/
theorem middle_new {q a b : Fin 5} (hq : q ∉ P) (ha : a ≠ q) (hb : b ≠ q) (hab : a ≠ b) :
    c q (edgeMiddle (place q a) (place q b)) ∈ inner ↔ P ⊆ {a, b} := by
  rw [h.new_mem_inner_iff q hq, ModelBall.point_edgeMiddle ha hb]
  simp only [edgeMiddle_apply hab, Finset.subset_iff, Finset.mem_insert, Finset.mem_singleton]
  exact forall₂_congr fun p _ => by split <;> simp [*]

include h in
/-- The vertices of the first side over the inner part. -/
theorem vertex_old {p a : Fin 5} (hp : p ∈ P) (ha : a ≠ p) :
    T.cell (old p) (stdSimplex.vertex (place p a)) ∈ F '' inner ↔ Pᶜ ⊆ {a} := by
  rw [h.cell_old p hp]
  refine ⟨fun ⟨x, hx, e⟩ => ?_, fun hsub => ⟨_, ?_, rfl⟩⟩
  · obtain rfl := h.injective_inner _ _ hx e
    have := (h.old_mem_inner_iff p hp _).1 hx
    rw [ModelBall.point_vertex ha] at this
    exact fun q hq => Finset.mem_singleton.2 <| by_contra fun hne =>
      (this q (Finset.mem_compl.1 hq)).ne' (by simp [stdSimplex.vertex_coe, hne])
  · rw [h.old_mem_inner_iff p hp, ModelBall.point_vertex ha]
    intro q hq
    rw [Finset.mem_singleton.1 (hsub (Finset.mem_compl.2 hq))]
    simp [stdSimplex.vertex_coe]

include h in
/-- The vertices of the second side over the inner part. -/
theorem vertex_new {q a : Fin 5} (hq : q ∉ P) (ha : a ≠ q) :
    T'.cell (new q) (stdSimplex.vertex (place q a)) ∈ F '' inner ↔ P ⊆ {a} := by
  rw [h.cell_new q hq]
  refine ⟨fun ⟨x, hx, e⟩ => ?_, fun hsub => ⟨_, ?_, rfl⟩⟩
  · obtain rfl := h.injective_inner _ _ hx e
    have := (h.new_mem_inner_iff q hq _).1 hx
    rw [ModelBall.point_vertex ha] at this
    exact fun p hp => Finset.mem_singleton.2 <| by_contra fun hne =>
      (this p hp).ne' (by simp [stdSimplex.vertex_coe, hne])
  · rw [h.new_mem_inner_iff q hq, ModelBall.point_vertex ha]
    intro p hp
    rw [Finset.mem_singleton.1 (hsub hp)]
    simp [stdSimplex.vertex_coe]

include h in
/-- **The two sides with one family of degrees.** -/
theorem exists_isSide {G : Type w'} [Group G] (ρ : PathDegree W G) :
    ∃ g : Fin 5 → Fin 5 → G, (∀ a b e, g a b * g b e = g a e) ∧
      IsSide ρ c F inner g T P old ∧ IsSide ρ c F inner g T' Pᶜ new := by
  obtain ⟨u, hu⟩ := h.exists_carrier
  let E : ∀ a b : Fin 5, Path (u (stdSimplex.vertex a)) (u (stdSimplex.vertex b)) := fun a b =>
    (edgeCurve a b).map u.continuous
  refine ⟨fun a b => ρ.deg (E a b), fun a b e => ?_,
    ⟨h.cell_old, fun p hp a b ha hb => ρ.deg_eq_of_apply_eq _ _ fun s => ?_, h.coord_eq,
      fun p hp q hq y y' e => ?_, fun p hp a b ha hb hab => h.middle_old hp ha hb hab,
      h.injective_inner, h.off_inner_old⟩,
    ⟨fun q hq => h.cell_new q (Finset.mem_compl.1 hq),
      fun q hq a b ha hb => ρ.deg_eq_of_apply_eq _ _ fun s => ?_, h.coord_eq,
      fun q hq q' hq' => h.point_eq q (Finset.mem_compl.1 hq) q' (Finset.mem_compl.1 hq'),
      fun q hq a b ha hb hab => (compl_compl P).symm ▸
        h.middle_new (Finset.mem_compl.1 hq) ha hb hab,
      h.injective_inner, h.off_inner_new⟩⟩
  · have : ContractibleSpace (stdSimplex ℝ (Fin 5)) :=
      (convex_stdSimplex ℝ (Fin 5)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
    have hh := (SimplyConnectedSpace.paths_homotopic ((edgeCurve a b).trans (edgeCurve b e))
      (edgeCurve a e)).map u
    rw [Path.map_trans] at hh
    rw [← ρ.deg_trans]
    exact ρ.deg_congr hh
  · show T.cell (old p) _ = u (edgeCurve a b s)
    rw [h.cell_old p hp, hu, ModelBall.point_edgeCurve ha hb]
  · exact h.point_eq_old hp hq e
  · show T'.cell (new q) _ = u (edgeCurve a b s)
    rw [h.cell_new q (Finset.mem_compl.1 hq), hu, ModelBall.point_edgeCurve ha hb]

end IsPatternExchange

section Oriented

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {A : Set M} {o : Manifold.Orientation (𝓡∂ 3) M} {T T' : TetraSystem M A}
  {P : Finset (Fin 5)} {old new : Fin 5 → _} {outside : Fin T.card → Fin T'.card}
  {c : Fin 5 → stdSimplex ℝ (Fin 4) → Z} {F : Z → M} {inner : Set Z}

/-- **The exchange keeps the orientation.**  The chains differ by the boundary of the carried
simplex on five vertices. -/
theorem IsPatternExchange.isOriented
    (h : IsPatternExchange c F inner T T' P old new outside) (hpat : T.IsPattern P old)
    (hT : T.IsOriented o) : T'.IsOriented o := by
  classical
  obtain ⟨u, hu⟩ := h.exists_carrier
  obtain ⟨σ, hσ, hσ'⟩ := h.exists_sign
  set r : ℤ := if σ then -1 else 1 with hr
  let f : ∀ R : TetraSystem M A, Fin R.card → singularChain M 3 := fun R t =>
    Finsupp.single (SingularSimplex.ofMap (R.cell t)) (if R.positive t then (-1 : ℤ) else 1)
  let face : Fin 5 → singularChain M 3 := fun i =>
    Finsupp.single (SingularSimplex.ofMap
      (u.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩)) ((-1) ^ (i : ℕ) * r)
  have hb : singularChainBoundary M 4 (Finsupp.single (SingularSimplex.ofMap u) r) =
      ∑ i, face i := by
    rw [singularChainBoundary_single_eq_sum_single]
    exact Finset.sum_congr rfl fun i _ => by rw [SingularSimplex.δ_ofMap]
  -- the faces of the carried simplex, each with the sign of its tetrahedron
  have hold : ∀ p ∈ P, f T (old p) = -face p := fun p hp => by
    rw [← Finsupp.single_neg]
    refine congrArg₂ Finsupp.single (congrArg SingularSimplex.ofMap
      (ContinuousMap.ext fun y => (h.cell_old p hp y).trans (hu p y))) ?_
    rw [hr, hσ p hp]
    cases σ <;> rcases Nat.even_or_odd (p : ℕ) with hp' | hp' <;>
      simp [hp', Nat.not_even_iff_odd.2, hp'.neg_one_pow]
  have hnew : ∀ q ∈ Pᶜ, f T' (new q) = face q := fun q hq => by
    refine congrArg₂ Finsupp.single (congrArg SingularSimplex.ofMap (ContinuousMap.ext fun y =>
      (h.cell_new q (Finset.mem_compl.1 hq) y).trans (hu q y))) ?_
    rw [hr, hσ' q (Finset.mem_compl.1 hq)]
    cases σ <;> rcases Nat.even_or_odd (q : ℕ) with hq' | hq' <;>
      simp [hq', Nat.not_even_iff_odd.2, hq'.neg_one_pow]
  -- the chains of the systems
  have hmem : ∀ t, t ∈ (P.image old)ᶜ ↔ t ∉ old '' ↑P := fun t => by simp
  have hmem' : ∀ t, t ∈ (Pᶜ.image new)ᶜ ↔ t ∉ new '' ↑Pᶜ := fun t => by simp
  have hc : T.chain = ∑ p ∈ P, f T (old p) + ∑ t ∈ (P.image old)ᶜ, f T t := by
    rw [← Finset.sum_image hpat.injOn, Finset.sum_add_sum_compl]
    rfl
  have hc' : T'.chain = ∑ q ∈ Pᶜ, f T' (new q) + ∑ t ∈ (P.image old)ᶜ, f T t := by
    refine (Finset.sum_add_sum_compl (Pᶜ.image new) (f T')).symm.trans ?_
    rw [Finset.sum_image h.injOn_new]
    refine congrArg _ (Finset.sum_bij (fun t _ => outside t)
      (fun t ht => (hmem' _).2 (h.bijOn_outside.mapsTo ((hmem t).1 ht)))
      (fun t ht t' ht' e => h.bijOn_outside.injOn ((hmem t).1 ht) ((hmem t').1 ht') e)
      (fun q hq => ?_) fun t ht => ?_).symm
    · obtain ⟨t, ht, rfl⟩ := h.bijOn_outside.surjOn ((hmem' q).1 hq)
      exact ⟨t, (hmem t).2 ht, rfl⟩
    · simp only [f, h.cell_outside t ((hmem t).1 ht), h.positive_outside t ((hmem t).1 ht)]
  have e : T'.chain = T.chain + singularChainBoundary M 4
      (Finsupp.single (SingularSimplex.ofMap u) r) := by
    rw [hc, hc', hb, Finset.sum_congr rfl hold, Finset.sum_congr rfl hnew, Finset.sum_neg_distrib,
      ← Finset.sum_add_sum_compl P face]
    abel
  show Manifold.IsFundamentalCycle o T'.chain
  rw [e]
  exact hT.add_singularChainBoundary _ rfl

end Oriented

variable {T : TetraSystem W B} {P : Finset (Fin 5)} {old : Fin 5 → Fin T.card}

/-- **The first side in the system.**  A map of the facets that miss `P` carries them to the
pattern; over their inner part, where no other coordinate vanishes, it meets only the pattern. -/
theorem IsPattern.exists_sideMap (hpat : T.IsPattern P old) (hglue : T.IsGlued) :
    ∃ G : C({x : stdSimplex ℝ (Fin 5) // ∃ p ∈ P, x p = 0}, W),
      (∀ p ∈ P, ∀ y x, x.1 = point p y → G x = T.cell (old p) y) ∧
      ∀ x, (∀ q ∉ P, 0 < x.1 q) → ∀ t y, T.cell t y = G x →
        ∃ p ∈ P, t = old p ∧ point p y = x.1 := by
  classical
  have hread : ∀ z : {x : stdSimplex ℝ (Fin 5) // ∃ p ∈ P, x p = 0},
      ∃ p ∈ P, ∃ u, point p u = z.1 := fun z => ModelBall.exists_point_eq z.2
  have : CompactSpace (stdSimplex ℝ (Fin 4)) := isCompact_iff_compactSpace.1
    (isCompact_stdSimplex ℝ (Fin 4))
  let q : C((Σ _ : {p // p ∈ P}, stdSimplex ℝ (Fin 4)),
      {x : stdSimplex ℝ (Fin 5) // ∃ p ∈ P, x p = 0}) :=
    ⟨fun z => ⟨point z.1.1 z.2, z.1.1, z.1.2, ModelBall.point_apply_self _ _⟩,
      continuous_sigma fun p => (ModelBall.continuous_point p.1).subtype_mk _⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous (fun z => by
    obtain ⟨p, hp, u, hu⟩ := hread z
    exact ⟨⟨⟨p, hp⟩, u⟩, Subtype.ext hu⟩) q.continuous
  let F : C((Σ _ : {p // p ∈ P}, stdSimplex ℝ (Fin 4)), W) :=
    ⟨fun z => T.cell (old z.1.1) z.2, continuous_sigma fun p => (T.cell (old p.1)).continuous⟩
  have hF : FactorsThrough F q := fun z z' e =>
    hpat.cell_eq_of_point_eq z.1.2 z'.1.2 (congrArg Subtype.val e)
  obtain ⟨G, hG⟩ : ∃ G, ∀ z, G (q z) = F z :=
    ⟨hq.lift F hF, fun z => DFunLike.congr_fun (hq.lift_comp F hF) z⟩
  have hG' : ∀ p (hp : p ∈ P) y x, x.1 = point p y → G x = T.cell (old p) y := fun p hp y x e =>
    (congrArg G (Subtype.ext e : x = q ⟨⟨p, hp⟩, y⟩)).trans (hG _)
  refine ⟨G, hG', fun x hx t y e => ?_⟩
  let inv : Fin T.card × stdSimplex ℝ (Fin 4) → Prop := fun a =>
    ∃ p ∈ P, a.1 = old p ∧ point p a.2 = x.1
  have step : ∀ {a b}, T.Glue a b → inv a → inv b := by
    rintro ⟨a, ya⟩ ⟨b, yb⟩ ⟨ja, jb, w, hm, rfl, rfl⟩ ⟨p, hp, rfl, hpx⟩
    dsimp only at hm hpx ⊢
    obtain ⟨s, hsp, rfl⟩ : ∃ s, s ≠ p ∧ place p s = ja :=
      ⟨_, Fin.succAbove_ne p ja, place_succAbove p ja⟩
    have hs : s ∈ P := by
      by_contra hs
      have := hx s hs
      refine this.ne' ?_
      rw [← hpx]
      have hz := ModelBall.point_apply p (stdSimplex.map (place p s).succAbove w) (place p s)
      rw [succAbove_place hsp] at hz
      exact hz.trans (stdSimplex.map_succAbove_apply_self _ _)
    rw [hpat.mate_old p hp s hs hsp.symm] at hm
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some_injective _ hm)
    exact ⟨s, hs, rfl, (ModelBall.point_face_comm hsp w).symm.trans hpx⟩
  have hgen : ∀ a b, Relation.EqvGen T.Glue a b → (inv a ↔ inv b) := by
    intro a b hab
    induction hab with
    | rel a b h => exact ⟨step h, step (T.glue_symm h)⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  obtain ⟨p, hp, u, hu⟩ := hread x
  exact (hgen _ _ (hglue (old p, u) (t, y) (by rw [← hG' p hp u x hu.symm, e]))).1
    ⟨p, hp, rfl, hu⟩

/-- The tetrahedra after an exchange: those that stay and the facets of the other side. -/
abbrev ExchangeIndex (P : Finset (Fin 5)) (old : Fin 5 → Fin T.card) : Type :=
  {t // t ∉ old '' ↑P} ⊕ {q // q ∉ P}

/-- A face of a tetrahedron after the exchange that is not between two new tetrahedra. -/
def IsOuterFace (a : ExchangeIndex P old × Fin 4) : Prop :=
  ∀ q, a.1 = Sum.inr q → q.1.succAbove a.2 ∈ P

/-- The face of the first system that an outer face takes over. -/
def patternFace (a : ExchangeIndex P old × Fin 4) : Fin T.card × Fin 4 :=
  Sum.elim (fun t => (t.1, a.2))
    (fun q => (old (q.1.succAbove a.2), place (q.1.succAbove a.2) q.1)) a.1

theorem isOuterFace_inl (t : {t // t ∉ old '' ↑P}) (j : Fin 4) :
    IsOuterFace (P := P) (old := old) (Sum.inl t, j) :=
  fun _ e => absurd e Sum.inl_ne_inr

theorem isOuterFace_inr (q : {q // q ∉ P}) {p : Fin 5} (hp : p ∈ P) :
    IsOuterFace (old := old) (Sum.inr q, place q.1 p) := fun q' e => by
  obtain rfl := Sum.inr_injective e
  rwa [succAbove_place fun e : p = q.1 => q.2 (e ▸ hp)]

theorem patternFace_inr (q : {q // q ∉ P}) {p : Fin 5} (hp : p ∈ P) :
    patternFace (old := old) (Sum.inr q, place q.1 p) = (old p, place p q.1) := by
  show (old _, place _ _) = _
  rw [succAbove_place fun e : p = q.1 => q.2 (e ▸ hp)]

/-- A face is outer or between two new tetrahedra. -/
theorem isOuterFace_or (a : ExchangeIndex P old × Fin 4) :
    IsOuterFace a ∨ ∃ q s : {q // q ∉ P}, s.1 ≠ q.1 ∧ a = (Sum.inr q, place q.1 s.1) := by
  obtain ⟨t | q, j⟩ := a
  · exact Or.inl (isOuterFace_inl t j)
  · by_cases hs : q.1.succAbove j ∈ P
    · exact Or.inl fun q' e => by rwa [← Sum.inr_injective e]
    · exact Or.inr ⟨q, ⟨_, hs⟩, Fin.succAbove_ne q.1 j, by rw [place_succAbove]⟩

theorem IsOuterFace.eq_inl_or_inr {a : ExchangeIndex P old × Fin 4} (ha : IsOuterFace a) :
    (∃ t j, a = (Sum.inl t, j)) ∨ ∃ (q : {q // q ∉ P}) (p : Fin 5),
      p ∈ P ∧ p ≠ q.1 ∧ a = (Sum.inr q, place q.1 p) := by
  obtain ⟨t | q, j⟩ := a
  · exact Or.inl ⟨t, j, rfl⟩
  · exact Or.inr ⟨q, _, ha q rfl, Fin.succAbove_ne q.1 j, by rw [place_succAbove]⟩

theorem IsPattern.patternFace_injOn (hpat : T.IsPattern P old) :
    InjOn patternFace {a : ExchangeIndex P old × Fin 4 | IsOuterFace a} := by
  intro a ha b hb e
  rcases ha.eq_inl_or_inr with ⟨t, j, rfl⟩ | ⟨q, p, hp, hpq, rfl⟩ <;>
    rcases hb.eq_inl_or_inr with ⟨t', j', rfl⟩ | ⟨q', p', hp', hpq', rfl⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (congrArg Sum.inl (Subtype.ext e₁)) e₂
  · rw [patternFace_inr _ hp'] at e
    exact absurd ⟨p', hp', (Prod.ext_iff.1 e).1.symm⟩ t.2
  · rw [patternFace_inr _ hp] at e
    exact absurd ⟨p, hp, (Prod.ext_iff.1 e).1⟩ t'.2
  · rw [patternFace_inr _ hp, patternFace_inr _ hp'] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain rfl := hpat.injOn hp hp' e₁
    have : q.1 = q'.1 := by
      rw [← succAbove_place hpq.symm, ← succAbove_place hpq'.symm]
      exact congrArg p.succAbove e₂
    rw [Subtype.ext this]

/-- **The gluing after the exchange**: outer faces as the faces that they take over, the others
along the common triangles of the new tetrahedra. -/
theorem IsPattern.exists_rematch (hpat : T.IsPattern P old) (hB₀ : B = ∅) :
    ∃ mu : ExchangeIndex P old × Fin 4 → ExchangeIndex P old × Fin 4,
      (∀ a, mu (mu a) = a) ∧
      (∀ a, IsOuterFace a →
        IsOuterFace (mu a) ∧ T.mate (patternFace a) = some (patternFace (mu a))) ∧
      ∀ q s : {q // q ∉ P}, s.1 ≠ q.1 →
        mu (Sum.inr q, place q.1 s.1) = (Sum.inr s, place s.1 q.1) := by
  classical
  -- outer faces are glued to each other
  have hrange : ∀ a : ExchangeIndex P old × Fin 4, IsOuterFace a →
      ∃ b : ExchangeIndex P old × Fin 4, IsOuterFace b ∧
        T.mate (patternFace a) = some (patternFace b) := by
    intro a ha
    obtain ⟨⟨t, j⟩, hm⟩ := T.exists_mate hB₀ (patternFace a)
    by_cases ht : t ∈ old '' ↑P
    · obtain ⟨p, hp, rfl⟩ := ht
      obtain ⟨s, hsp, rfl⟩ : ∃ s, s ≠ p ∧ place p s = j :=
        ⟨_, Fin.succAbove_ne p j, place_succAbove p j⟩
      by_cases hs : s ∈ P
      · exfalso
        have h' := T.mate_symm _ _ hm
        rw [hpat.mate_old p hp s hs hsp.symm] at h'
        have e := (Option.some_injective _ h').symm
        rcases ha.eq_inl_or_inr with ⟨t, i, rfl⟩ | ⟨q, p', hp', hpq, rfl⟩
        · exact t.2 ⟨s, hs, (Prod.ext_iff.1 e).1.symm⟩
        · rw [patternFace_inr _ hp'] at e
          obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
          obtain rfl := hpat.injOn hp' hs e₁
          have : q.1 = p := by
            rw [← succAbove_place hpq.symm, ← succAbove_place hsp.symm]
            exact congrArg p'.succAbove e₂
          exact q.2 (this ▸ hp)
      · exact ⟨(Sum.inr ⟨s, hs⟩, place s p), isOuterFace_inr ⟨s, hs⟩ hp,
          by rw [hm]; exact congrArg some (patternFace_inr ⟨s, hs⟩ hp).symm⟩
    · exact ⟨(Sum.inl ⟨t, ht⟩, j), isOuterFace_inl _ _, hm⟩
  -- the gluing
  let swap : ExchangeIndex P old × Fin 4 → ExchangeIndex P old × Fin 4 := fun a =>
    Sum.elim (fun _ => a) (fun q => if h : q.1.succAbove a.2 ∉ P then
      (Sum.inr ⟨_, h⟩, place (q.1.succAbove a.2) q.1) else a) a.1
  let mu : ExchangeIndex P old × Fin 4 → ExchangeIndex P old × Fin 4 := fun a =>
    if h : IsOuterFace a then (hrange a h).choose else swap a
  have hmu : ∀ a : ExchangeIndex P old × Fin 4, IsOuterFace a →
      IsOuterFace (mu a) ∧ T.mate (patternFace a) = some (patternFace (mu a)) := fun a ha => by
    simp only [mu, dif_pos ha]
    exact (hrange a ha).choose_spec
  have hmu_in : ∀ q s : {q // q ∉ P}, s.1 ≠ q.1 →
      mu (Sum.inr q, place q.1 s.1) = (Sum.inr s, place s.1 q.1) := by
    intro q s hsq
    have he : q.1.succAbove (place q.1 s.1) = s.1 := succAbove_place hsq
    have hno : ¬IsOuterFace (old := old) (Sum.inr q, place q.1 s.1) := fun h => s.2 (he ▸ h q rfl)
    have hn : q.1.succAbove (place q.1 s.1) ∉ P := he.symm ▸ s.2
    simp only [mu, dif_neg hno, swap, Sum.elim_inr, dif_pos hn]
    exact Prod.ext (congrArg Sum.inr (Subtype.ext he)) (congrArg (fun x => place x q.1) he)
  have hmu_mu : ∀ a : ExchangeIndex P old × Fin 4, mu (mu a) = a := by
    intro a
    rcases isOuterFace_or a with ha | ⟨q, s, hs, rfl⟩
    · obtain ⟨hb, hm⟩ := hmu a ha
      obtain ⟨hc, hm'⟩ := hmu _ hb
      exact hpat.patternFace_injOn hc ha
        (Option.some_injective _ (hm'.symm.trans (T.mate_symm _ _ hm)))
    · rw [hmu_in q s hs, hmu_in s q hs.symm]
  exact ⟨mu, hmu_mu, hmu, hmu_in⟩

/-- **The exchange of a pattern.** -/
theorem IsPattern.exists_patternExchange (hpat : T.IsPattern P old) (hB₀ : B = ∅)
    (hglue : T.IsGlued) (hP : P.Nonempty) (hP' : Pᶜ.Nonempty) :
    ∃ (Z : Type) (c : Fin 5 → stdSimplex ℝ (Fin 4) → Z) (F : Z → W) (inner : Set Z)
      (T' : TetraSystem W B) (new : Fin 5 → Fin T'.card) (outside : Fin T.card → Fin T'.card),
      IsPatternExchange c F inner T T' P old new outside := by
  classical
  obtain ⟨flat, hflatP, hflatId, hflatInj, hflatSurj, hflatPos⟩ := ModelBall.exists_flatten hP hP'
  obtain ⟨σ, hσ⟩ := hpat.exists_sign hP
  obtain ⟨q₀, hq₀'⟩ := id hP'
  have hq₀ : q₀ ∉ P := Finset.mem_compl.1 hq₀'
  let U : Type := {x : stdSimplex ℝ (Fin 5) // ∃ p ∈ P, x p = 0}
  let hz : C(stdSimplex ℝ (Fin 5), U) :=
    ⟨fun x => ⟨flat x, hflatP x⟩, flat.continuous.subtype_mk _⟩
  have hkeep : ∀ p ∈ P, ∀ y, flat (point p y) = point p y := fun p hp y =>
    hflatId _ ⟨p, hp, ModelBall.point_apply_self p y⟩
  have hside : ∀ q ∉ P, ∀ y, ∃ q' ∉ P, point q y q' = 0 := fun q hq y =>
    ⟨q, hq, ModelBall.point_apply_self q y⟩
  have hread : ∀ z : U, ∃ p ∈ P, ∃ u, point p u = z.1 := fun z => ModelBall.exists_point_eq z.2
  obtain ⟨G, hG', hown'⟩ := hpat.exists_sideMap hglue
  have hG : ∀ p ∈ P, ∀ y, G (hz (point p y)) = T.cell (old p) y := fun p hp y =>
    hG' p hp y _ (hkeep p hp y)
  let inner : Set U := {x | ∀ q ∉ P, 0 < x.1 q}
  have hown : ∀ x ∈ inner, ∀ t y, T.cell t y = G x →
      ∃ p ∈ P, t = old p ∧ point p y = x.1 := hown'
  -- the tetrahedra of the new system, named by those that stay and the other facets
  let I := ExchangeIndex P old
  let cellI : I → C(stdSimplex ℝ (Fin 4), W) := Sum.elim (fun t => T.cell t.1)
    fun q => G.comp (hz.comp ⟨point q.1, ModelBall.continuous_point q.1⟩)
  let posI : I → Bool := Sum.elim (fun t => T.positive t.1)
    fun q => xor (!σ) (decide (Even ((q.1 : Fin 5) : ℕ)))
  obtain ⟨mu, hmu_mu, hmu, hmu_in⟩ := hpat.exists_rematch hB₀
  have hface : ∀ a : I × Fin 4, IsOuterFace a → ∀ w, cellI a.1 (stdSimplex.map a.2.succAbove w) =
      T.cell (patternFace a).1 (stdSimplex.map (patternFace a).2.succAbove w) := by
    intro a ha w
    rcases ha.eq_inl_or_inr with ⟨t, j, rfl⟩ | ⟨q, p, hp, hpq, rfl⟩
    · rfl
    · rw [patternFace_inr q hp]
      show G (hz (point q.1 _)) = _
      rw [ModelBall.point_face_comm hpq w, hG p hp]
  have hdir : ∀ a : I × Fin 4, (posI (mu a).1 == DualModel.isUpper (mu a).2) =
      !(posI a.1 == DualModel.isUpper a.2) := by
    intro a
    have keyOut : ∀ (σ : Bool) (p q : Fin 5), p ≠ q →
        (xor (!σ) (decide (Even (q : ℕ))) == DualModel.isUpper (place q p)) =
          (xor σ (decide (Even (p : ℕ))) == DualModel.isUpper (place p q)) := by decide
    have keyIn : ∀ (τ : Bool) (s q : Fin 5), s ≠ q →
        (xor τ (decide (Even (s : ℕ))) == DualModel.isUpper (place s q)) =
          !(xor τ (decide (Even (q : ℕ))) == DualModel.isUpper (place q s)) := by decide
    have outgoing : ∀ a : I × Fin 4, IsOuterFace a → (posI a.1 == DualModel.isUpper a.2) =
        (T.positive (patternFace a).1 == DualModel.isUpper (patternFace a).2) := by
      intro a ha
      rcases ha.eq_inl_or_inr with ⟨t, j, rfl⟩ | ⟨q, p, hp, hpq, rfl⟩
      · rfl
      · rw [patternFace_inr q hp, hσ p hp]
        exact keyOut σ p q.1 hpq
    rcases isOuterFace_or a with ha | ⟨q, s, hs, rfl⟩
    · rw [outgoing a ha, outgoing _ (hmu a ha).1, T.direction _ _ (hmu a ha).2, Bool.not_not]
    · rw [hmu_in q s hs]
      exact keyIn (!σ) s.1 q.1 hs
  -- points that stand for a point
  let R : I × stdSimplex ℝ (Fin 4) → Fin T.card × stdSimplex ℝ (Fin 4) → Prop := fun a x =>
    (∃ t, a.1 = Sum.inl t ∧ x = (t.1, a.2)) ∨ ∃ (q : {q // q ∉ P}) (p : Fin 5),
      p ∈ P ∧ a.1 = Sum.inr q ∧ x.1 = old p ∧ point p x.2 = flat (point q.1 a.2)
  have hR : ∀ a, ∃ x, R a x ∧ T.cell x.1 x.2 = cellI a.1 a.2 := by
    rintro ⟨t | q, y⟩
    · exact ⟨_, Or.inl ⟨t, rfl, rfl⟩, rfl⟩
    · obtain ⟨p, hp, u, hu⟩ := hread (hz (point q.1 y))
      exact ⟨(old p, u), Or.inr ⟨q, p, hp, rfl, rfl, hu⟩,
        (hG p hp u).symm.trans (congrArg G (Subtype.ext ((hkeep p hp u).trans hu)))⟩
  have hback : ∀ (a : I × stdSimplex ℝ (Fin 4)) x (b : I × Fin 4) w,
      R a x → IsOuterFace b → (∀ l, w l ≠ 0) → x.1 = (patternFace b).1 →
      x.2 = stdSimplex.map (patternFace b).2.succAbove w →
      a = (b.1, stdSimplex.map b.2.succAbove w) := by
    rintro ⟨c, y⟩ ⟨x, u⟩ b w hx hb hw ex eu
    rcases hb.eq_inl_or_inr with ⟨t, j, rfl⟩ | ⟨q, p, hp, hpq, rfl⟩
    · rcases hx with ⟨t', ec, e⟩ | ⟨q', p', hp', -, e, -⟩
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        exact Prod.ext (ec.trans (congrArg Sum.inl (Subtype.ext (e₁.symm.trans ex))))
          (e₂.symm.trans eu)
      · exact absurd ⟨p', hp', e.symm.trans ex⟩ t.2
    · rw [patternFace_inr q hp] at ex eu
      rcases hx with ⟨t', -, e⟩ | ⟨q', p', hp', ec, e, hpu⟩
      · exact absurd ⟨p, hp, ex.symm.trans (Prod.ext_iff.1 e).1⟩ t'.2
      · dsimp only at ec e hpu ex eu ⊢
        obtain rfl := hpat.injOn hp' hp (e.symm.trans ex)
        rw [eu, ← ModelBall.point_face_comm hpq w] at hpu
        have h0 : ∃ p ∈ P, point q.1 (stdSimplex.map (place q.1 p').succAbove w) p = 0 :=
          ⟨p', hp', by
            rw [ModelBall.point_face_comm hpq w]
            exact ModelBall.point_apply_self _ _⟩
        rw [← hflatId _ h0] at hpu
        have hpt := (hflatInj _ _ (hside _ q.2 _) (hside _ q'.2 _) hpu).symm
        have hqq : q'.1 = q.1 := by
          by_contra hne
          obtain ⟨v, -, hv⟩ := ModelBall.exists_face_of_point_eq (Ne.symm hne) hpt
          have hzero : stdSimplex.map (place q.1 p').succAbove w (place q.1 q'.1) = 0 := by
            rw [hv]
            exact stdSimplex.map_succAbove_apply_self _ _
          have hpl : place q.1 q'.1 = place q.1 p' := by
            by_contra hne'
            obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne'
            rw [← hl] at hzero
            exact hw l ((stdSimplex.map_succAbove_apply _ _ l).symm.trans hzero)
          refine q'.2 (?_ : q'.1 ∈ P)
          rwa [← succAbove_place hne, hpl, succAbove_place hpq]
        rw [hqq] at hpt
        exact Prod.ext (ec.trans (congrArg Sum.inr (Subtype.ext hqq)))
          (ModelBall.point_injective _ hpt)
  have hinj : ∀ (t t' : I) (y y' : stdSimplex ℝ (Fin 4)),
      (Finset.univ.filter fun i => y i = 0).card ≤ 1 → cellI t y = cellI t' y' →
        (t = t' ∧ y = y') ∨ ∃ j j', mu (t, j) = (t', j') ∧ y j = 0 ∧ y' j' = 0 ∧
          ∀ i, y (j.succAbove i) = y' (j'.succAbove i) := by
    intro t t' y y' hy e
    obtain ⟨x', hx', hx'cell⟩ := hR (t', y')
    by_cases hface_zero : ∃ j, y j = 0 ∧ IsOuterFace (t, j)
    · obtain ⟨j, hj, hout⟩ := hface_zero
      obtain ⟨w, hw⟩ := stdSimplex.exists_map_succAbove_eq j y hj
      subst hw
      have hw : ∀ l, w l ≠ 0 := fun l hl => Fin.succAbove_ne j l (Finset.card_le_one.1 hy _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (stdSimplex.map_succAbove_apply _ _ l).trans hl⟩) _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
      have hcard : (Finset.univ.filter fun i =>
          stdSimplex.map (patternFace (t, j)).2.succAbove w i = 0).card ≤ 1 :=
        card_zero_le_one_face hy
      rcases T.cell_injective (patternFace (t, j)).1 x'.1 _ x'.2 hcard
          ((hface (t, j) hout w).symm.trans (e.trans hx'cell.symm)) with
        ⟨e₁, e₂⟩ | ⟨j₁, j₂, hm, hj₁, hj₂, hc⟩
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hback _ _ _ w hx' hout hw e₁.symm e₂.symm)
        exact Or.inl ⟨h₁.symm, h₂.symm⟩
      · obtain rfl := eq_of_open_face_eq_zero hcard hj₁
        obtain ⟨hout', hm'⟩ := hmu (t, j) hout
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (Option.some_injective _ (hm.symm.trans hm'))
        obtain ⟨w', hw'⟩ := stdSimplex.exists_map_succAbove_eq j₂ x'.2 hj₂
        obtain rfl : w = w' := stdSimplex.ext (funext fun l => by
          have := hc l
          rw [← hw'] at this
          exact (stdSimplex.map_succAbove_apply _ _ l).symm.trans
            (this.trans (stdSimplex.map_succAbove_apply _ _ l)))
        dsimp only at e₁ e₂
        rw [e₂] at hw'
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hback _ _ _ w hx' hout' hw e₁ hw'.symm)
        dsimp only at h₁ h₂
        refine Or.inr ⟨j, (mu (t, j)).2, Prod.ext h₁.symm rfl,
          stdSimplex.map_succAbove_apply_self _ _, ?_, fun l => ?_⟩
        · rw [h₂]
          exact stdSimplex.map_succAbove_apply_self _ _
        · rw [h₂]
          exact (stdSimplex.map_succAbove_apply _ _ l).trans
            (stdSimplex.map_succAbove_apply _ _ l).symm
    push Not at hface_zero
    rcases t with t | q
    · rcases T.cell_injective t.1 x'.1 y x'.2 hy (e.trans hx'cell.symm) with
        ⟨e₁, e₂⟩ | ⟨j, -, -, hj, -⟩
      · rcases hx' with ⟨t'', ht, hx⟩ | ⟨q, p, hp, -, hp', -⟩
        · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hx
          exact Or.inl ⟨(congrArg Sum.inl (Subtype.ext (e₁.trans h₁))).trans ht.symm,
            e₂.trans h₂⟩
        · exact absurd ⟨p, hp, (e₁.trans hp').symm⟩ t.2
      · exact absurd (isOuterFace_inl t j) (hface_zero j hj)
    · have hpos : ∀ p ∈ P, 0 < point q.1 y p := fun p hp => by
        refine lt_of_le_of_ne ((point q.1 y).2.1 p) fun h0 => ?_
        have hpq : p ≠ q.1 := fun e => q.2 (e ▸ hp)
        refine hface_zero (place q.1 p) ?_ (isOuterFace_inr q hp)
        rw [← ModelBall.point_apply q.1 y, succAbove_place hpq]
        exact h0.symm
      obtain ⟨p, hp, hxp, hpu⟩ := hown (hz (point q.1 y)) (hflatPos _ hpos) x'.1 x'.2
        (hx'cell.trans e.symm)
      rcases hx' with ⟨t'', -, hx⟩ | ⟨q', p', hp', ht', hxp', hpu'⟩
      · exact absurd ⟨p, hp, hxp.symm.trans (Prod.ext_iff.1 hx).1⟩ t''.2
      dsimp only at ht' hpu'
      obtain rfl := hpat.injOn hp' hp (hxp'.symm.trans hxp)
      have hpt := (hflatInj _ _ (hside _ q'.2 _) (hside _ q.2 _) (hpu'.symm.trans hpu)).symm
      by_cases hqq : q'.1 = q.1
      · rw [hqq] at hpt
        exact Or.inl ⟨((congrArg Sum.inr (Subtype.ext hqq.symm)).trans ht'.symm),
          ModelBall.point_injective _ hpt⟩
      · obtain ⟨w, rfl, hw⟩ := ModelBall.exists_face_of_point_eq hqq hpt
        refine Or.inr ⟨place q.1 q'.1, place q'.1 q.1, ?_,
          stdSimplex.map_succAbove_apply_self _ _, ?_, fun l => ?_⟩
        · rw [hmu_in q q' hqq, ht']
        · rw [hw]
          exact stdSimplex.map_succAbove_apply_self _ _
        · rw [hw]
          exact (stdSimplex.map_succAbove_apply _ _ l).trans
            (stdSimplex.map_succAbove_apply _ _ l).symm
  -- the system
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let mate : Fin (Fintype.card I) × Fin 4 → Fin (Fintype.card I) × Fin 4 := fun a =>
    (e (mu (e.symm a.1, a.2)).1, (mu (e.symm a.1, a.2)).2)
  have hmate : ∀ a, (e.symm (mate a).1, (mate a).2) = mu (e.symm a.1, a.2) := fun a =>
    Prod.ext (e.symm_apply_apply _) rfl
  let T' : TetraSystem W B :=
    { card := Fintype.card I
      cell := fun t => cellI (e.symm t)
      positive := fun t => posI (e.symm t)
      mate := fun a => some (mate a)
      mate_symm := fun a b h => by
        obtain rfl := Option.some_injective _ h
        have := hmu_mu (e.symm a.1, a.2)
        rw [← hmate] at this
        refine congrArg some (Prod.ext ?_ ((congrArg Prod.snd this).trans rfl))
        show e (mu (e.symm (mate a).1, (mate a).2)).1 = a.1
        rw [this, Equiv.apply_symm_apply]
      mate_ne := fun a h => by
        have hh := hmate a
        rw [Option.some_injective _ h] at hh
        rcases isOuterFace_or (e.symm a.1, a.2) with ha | ⟨q, s, hs, hqs⟩
        · have := (hmu _ ha).2
          rw [← hh] at this
          exact T.mate_ne _ this
        · rw [hqs, hmu_in q s hs] at hh
          exact hs (congrArg Subtype.val (Sum.inr_injective (Prod.ext_iff.1 hh).1)).symm
      cell_face := fun a b h w => by
        obtain rfl := Option.some_injective _ h
        have hh := hmate a
        show cellI (e.symm a.1) _ = cellI (e.symm (mate a).1) _
        have h₁ : e.symm (mate a).1 = (mu (e.symm a.1, a.2)).1 := (Prod.ext_iff.1 hh).1
        have h₂ : (mate a).2 = (mu (e.symm a.1, a.2)).2 := (Prod.ext_iff.1 hh).2
        rw [h₁, h₂]
        rcases isOuterFace_or (e.symm a.1, a.2) with ha | ⟨q, s, hs, hqs⟩
        · rw [hface _ ha, hface _ (hmu _ ha).1]
          exact T.cell_face _ _ (hmu _ ha).2 w
        · have he₁ : e.symm a.1 = Sum.inr q := (Prod.ext_iff.1 hqs).1
          have he₂ : a.2 = place q.1 s.1 := (Prod.ext_iff.1 hqs).2
          rw [hqs, hmu_in q s hs, he₁, he₂]
          exact congrArg G (congrArg hz (ModelBall.point_face_comm hs w))
      direction := fun a b h => by
        obtain rfl := Option.some_injective _ h
        show (posI (e.symm a.1) == _) = !(posI (e.symm (mate a).1) == _)
        have h₁ : e.symm (mate a).1 = (mu (e.symm a.1, a.2)).1 := (Prod.ext_iff.1 (hmate a)).1
        have h₂ : (mate a).2 = (mu (e.symm a.1, a.2)).2 := (Prod.ext_iff.1 (hmate a)).2
        rw [h₁, h₂, hdir, Bool.not_not]
      cell_injective := fun t t' y y' hy h => by
        rcases hinj _ _ y y' hy h with ⟨h₁, h₂⟩ | ⟨j, j', hm, h⟩
        · exact Or.inl ⟨e.symm.injective h₁, h₂⟩
        · exact Or.inr ⟨j, j', congrArg some (Prod.ext
            (by show e (mu (e.symm t, j)).1 = t'; rw [hm]; exact e.apply_symm_apply t')
            (show (mu (e.symm t, j)).2 = j' by rw [hm])), h⟩
      cell_surjective := fun x => by
        obtain ⟨t, y, rfl⟩ := T.cell_surjective x
        by_cases ht : t ∈ old '' ↑P
        · obtain ⟨p, hp, rfl⟩ := ht
          obtain ⟨x, ⟨q, hq, hxq⟩, hx⟩ :=
            hflatSurj (point p y) ⟨p, hp, ModelBall.point_apply_self p y⟩
          obtain ⟨v, hv⟩ := stdSimplex.exists_map_succAbove_eq q x hxq
          refine ⟨e (Sum.inr ⟨q, hq⟩), v, ?_⟩
          show cellI (e.symm (e _)) v = _
          rw [e.symm_apply_apply, ← hG p hp]
          show G (hz (point q v)) = _
          exact congrArg G (Subtype.ext (by
            show flat (point q v) = flat (point p y)
            rw [point, hv, hx, hkeep p hp]))
        · exact ⟨e (Sum.inl ⟨t, ht⟩), y, by simp [cellI]⟩
      mem_boundary := fun t y _ => iff_of_false (fun h => notMem_empty _ (hB₀.subset h))
        fun ⟨j, _, h⟩ => Option.some_ne_none _ h }
  let new : Fin 5 → Fin T'.card := fun q =>
    e (Sum.inr (if h : q ∉ P then ⟨q, h⟩ else ⟨q₀, hq₀⟩))
  let outside : Fin T.card → Fin T'.card := fun t =>
    e (if h : t ∉ old '' ↑P then Sum.inl ⟨t, h⟩ else Sum.inr ⟨q₀, hq₀⟩)
  have hnew : ∀ q (hq : q ∉ P), new q = e (Sum.inr ⟨q, hq⟩) := fun q hq => by
    simp only [new, dif_pos hq]
  have houtside : ∀ t (ht : t ∉ old '' ↑P), outside t = e (Sum.inl ⟨t, ht⟩) := fun t ht => by
    simp only [outside, dif_pos ht]
  let c : Fin 5 → stdSimplex ℝ (Fin 4) → U := fun p y => hz (point p y)
  have hc : ∀ p ∈ P, ∀ y, (c p y).1 = point p y := hkeep
  have hbij : BijOn outside (old '' ↑P)ᶜ (new '' ↑Pᶜ)ᶜ := by
    refine ⟨fun t ht => ?_, fun t ht t' ht' h => ?_, fun t ht => ?_⟩
    · rintro ⟨q, hq, h⟩
      rw [hnew q (Finset.mem_compl.1 hq), houtside t ht] at h
      exact Sum.inr_ne_inl (e.injective h)
    · rw [houtside t ht, houtside t' ht'] at h
      exact congrArg Subtype.val (Sum.inl_injective (e.injective h))
    · obtain ⟨t | q, rfl⟩ := e.surjective t
      · exact ⟨t.1, t.2, houtside t.1 t.2⟩
      · exact absurd ⟨q.1, Finset.mem_compl.2 q.2, hnew q.1 q.2⟩ ht
  have hrep : IsReplacement c G T T' P old new outside := by
    refine ⟨fun p hp y => (hG p hp y).symm, fun q hq y => ?_, fun p q y y' h => congrArg hz h,
      fun q hq q' hq' y y' h => hflatInj _ _ (hside q hq y) (hside q' hq' y')
        (congrArg Subtype.val h), fun p hp y => ?_, fun q hq y => ?_, fun t ht => ?_,
      fun q hq q' hq' h => ?_, hbij⟩
    · show cellI (e.symm (new q)) y = _
      rw [hnew q hq, e.symm_apply_apply]
      rfl
    · obtain ⟨x, ⟨q, hq, hxq⟩, hx⟩ := hflatSurj (point p y) ⟨p, hp, ModelBall.point_apply_self p y⟩
      obtain ⟨v, hv⟩ := stdSimplex.exists_map_succAbove_eq q x hxq
      exact ⟨q, hq, v, Subtype.ext (by
        rw [hc p hp, ← hx]
        exact congrArg flat hv)⟩
    · obtain ⟨p, hp, u, hu⟩ := hread (c q y)
      exact ⟨p, hp, u, Subtype.ext ((hc p hp u).trans hu)⟩
    · show cellI (e.symm (outside t)) = _
      rw [houtside t ht, e.symm_apply_apply]
      rfl
    · rw [hnew q (Finset.mem_compl.1 hq), hnew q' (Finset.mem_compl.1 hq')] at h
      exact congrArg Subtype.val (Sum.inr_injective (e.injective h))
  refine ⟨U, c, G, inner, T', new, outside, ⟨hrep, hrep.isGlued hpat hglue, fun t ht => ?_,
    ⟨σ, hσ, fun q hq => ?_⟩, ⟨G.comp hz, fun p y => rfl⟩,
    fun {p q} hp hq {y y'} h =>
      (hc p hp y).symm.trans ((congrArg Subtype.val h).trans (hc q hq y')),
    fun p hp y => forall₂_congr fun q hq => by rw [hc p hp],
    fun q hq y => ⟨fun h p hp => ?_, hflatPos _⟩,
    fun x z hx h => ?_, fun x hx t ht y h => ?_, fun x hx t ht y h => ?_⟩⟩
  · show posI (e.symm (outside t)) = _
    rw [houtside t ht, e.symm_apply_apply]
    rfl
  · show posI (e.symm (new q)) = _
    rw [hnew q hq, e.symm_apply_apply]
    rfl
  · refine lt_of_le_of_ne ((point q y).2.1 p) fun h0 => ?_
    have := h q hq
    rw [show (c q y).1 = point q y from hflatId _ ⟨p, hp, h0.symm⟩,
      ModelBall.point_apply_self] at this
    exact lt_irrefl _ this
  · obtain ⟨p, hp, u, hu⟩ := hread z
    have hzu : hz (point p u) = z := Subtype.ext ((hkeep p hp u).trans hu)
    obtain ⟨p', hp', e', hpu⟩ := hown x hx (old p) u (by rw [← hG p hp, hzu, h])
    obtain rfl := hpat.injOn hp hp' e'
    exact Subtype.ext (hpu.symm.trans hu)
  · obtain ⟨p, hp, e', -⟩ := hown x hx t y h
    exact ht ⟨p, hp, e'.symm⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := hbij.surjOn ht
    rw [hrep.cell_outside t₀ ht₀] at h
    obtain ⟨p, hp, e', -⟩ := hown x hx t₀ y h
    exact ht₀ ⟨p, hp, e'.symm⟩

end TetraSystem

end DefectTQFT

end

/-
Layered triangulations of a pillow are sequences of diagonal flips.
-/
import Canon.Lemmas.FurtherTheory.ThreeDIndex.FlipCrossing

/-!
# Layered triangulations and diagonal flips

A layered triangulation of a polygonal pillow bridges between the triangulations of its two faces:
these are joined by a sequence of triangulations of the polygon, each obtained from the one before
by a diagonal flip, with one tetrahedron for each flip, whose vertices are the four of the flip.
-/

noncomputable section

open Set Hyperbolic
open scoped Manifold

namespace Checks.ThreeDIndex

open TuraevViro TuraevViro.GluedTetrahedra

/-- The triangles `t'` arise from the triangles `t` by a **diagonal flip** in the four-sided polygon
`Q`: the two triangles at its diagonal `a b` are replaced by those at its diagonal `c d`. -/
def IsDiagonalFlip {P : Type*} (Q : Set P) (t t' : Set (Set P)) : Prop :=
  ∃ a b c d, [a, b, c, d].Nodup ∧ Q = {a, b, c, d} ∧ {a, b, c} ∈ t ∧ {a, b, d} ∈ t ∧
    t' = (t \ {{a, b, c}, {a, b, d}}) ∪ {{c, d, a}, {c, d, b}}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)} {X Y : Set (T.Lift S × Fin 4)}

/-- The centre of an ideal triangle does not lie on one of its sides. -/
theorem centre_notMem {p q r : OnePoint ℂ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A : Set (OnePoint ℂ)} (hA : A ⊆ {q, r}) :
    (1 / 3 : ℝ) • (kleinPoint p + kleinPoint q + kleinPoint r) ∉
      convexHull ℝ (kleinPoint '' A) := by
  intro h
  have h' := convexHull_mono (image_mono hA) h
  rw [image_pair, convexHull_pair] at h'
  obtain ⟨a, b, -, -, hab, e⟩ := h'
  obtain rfl : b = 1 - a := by linarith
  -- the third vertex lies on the line through the two others
  have hp (i : Fin 3) : kleinPoint p i =
      (3 * a - 1) * kleinPoint q i + (2 - 3 * a) * kleinPoint r i := by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hs := FurtherTheory.sum_sq_kleinPoint
  have h0 : (3 * a - 1) * (2 - 3 * a) * ((kleinPoint q 0 - kleinPoint r 0) ^ 2 +
      (kleinPoint q 1 - kleinPoint r 1) ^ 2 + (kleinPoint q 2 - kleinPoint r 2) ^ 2) = 0 := by
    have := hs p
    rw [hp, hp, hp] at this
    linear_combination -this + (3 * a - 1) * hs q + (2 - 3 * a) * hs r
  have hinj := FurtherTheory.kleinPoint_injective
  rcases mul_eq_zero.1 h0 with h1 | h1
  · rcases mul_eq_zero.1 h1 with h1 | h1
    · refine hpr (hinj (funext fun i => ?_))
      rw [hp, h1, show 2 - 3 * a = 1 by linarith]
      ring
    · refine hpq (hinj (funext fun i => ?_))
      rw [hp, h1, show 3 * a - 1 = 1 by linarith]
      ring
  · refine hqr (hinj (funext fun i => ?_))
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      nlinarith [sq_nonneg (kleinPoint q 0 - kleinPoint r 0),
        sq_nonneg (kleinPoint q 1 - kleinPoint r 1), sq_nonneg (kleinPoint q 2 - kleinPoint r 2)]

/-- Triangulations of a polygon whose triangles all belong to another one are equal to it. -/
theorem image_sideVertices_eq (hX : IsPolygonTriangulation v F X)
    (hY : IsPolygonTriangulation v F Y) (h : sideVertices v '' X ⊆ sideVertices v '' Y) :
    sideVertices v '' X = sideVertices v '' Y := by
  refine h.antisymm ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hyF, hy3⟩ := hY.2.2.1 y hy
  obtain ⟨p, q, r, hpq, hpr, hqr, hV⟩ := ncard_eq_three.1 hy3
  -- the centre of the triangle lies in a triangle of `X`
  let c : Fin 3 → ℝ := (1 / 3 : ℝ) • (kleinPoint p + kleinPoint q + kleinPoint r)
  have hc : c ∈ convexHull ℝ (kleinPoint '' sideVertices v y) := by
    have := (convex_convexHull ℝ (kleinPoint '' sideVertices v y)).sum_mem (t := Finset.univ)
      (w := fun _ : Fin 3 => (1 / 3 : ℝ)) (z := ![kleinPoint p, kleinPoint q, kleinPoint r])
      (fun _ _ => by norm_num) (by simp) fun i _ => subset_convexHull ℝ _ (by
        fin_cases i
        exacts [⟨p, by simp [hV], rfl⟩, ⟨q, by simp [hV], rfl⟩, ⟨r, by simp [hV], rfl⟩])
    simpa [Fin.sum_univ_three, c, smul_add] using this
  have hcF := convexHull_mono (image_mono hyF) hc
  rw [← hX.2.2.2.1] at hcF
  obtain ⟨x, hx, hcx⟩ := mem_iUnion₂.1 hcF
  obtain ⟨z, hz, hzx⟩ := h ⟨x, hx, rfl⟩
  have hcz := hY.2.2.2.2 y hy z hz ⟨hc, hzx ▸ hcx⟩
  -- and that triangle has all its vertices
  refine ⟨x, hx, (eq_of_subset_of_ncard_le (fun u hu => ?_) ?_ (hzx ▸ finite_of_ncard_pos
    (by rw [(hY.2.2.1 z hz).2]; norm_num : 0 < (sideVertices v z).ncard))).symm⟩
  · by_contra hux
    have hsub : ∀ w ∈ sideVertices v y ∩ sideVertices v z, w ∈ ({p, q, r} : Set (OnePoint ℂ)) ∧
        w ≠ u := fun w hw => ⟨hV ▸ hw.1, fun e => hux (hzx ▸ e ▸ hw.2)⟩
    rw [hV] at hu
    rcases hu with rfl | rfl | rfl
    · exact centre_notMem hpq hpr hqr (fun w hw => (hsub w hw).1.resolve_left (hsub w hw).2) hcz
    · refine centre_notMem hpq.symm hqr hpr (fun w hw => ?_)
        (by rwa [add_comm (kleinPoint u)])
      obtain ⟨h1 | h1 | h1, h2⟩ := hsub w hw
      exacts [.inl h1, absurd h1 h2, .inr h1]
    · refine centre_notMem hpr.symm hqr.symm hpq (fun w hw => ?_)
        (by rwa [add_assoc, add_comm (kleinPoint u)])
      obtain ⟨h1 | h1 | h1, h2⟩ := hsub w hw
      exacts [.inl h1, .inr h1, absurd h1 h2]
  · rw [hy3, (hX.2.2.1 x hx).2]

/-- Gluing a tetrahedron onto two triangles of a triangulated polygon performs a diagonal flip in
the polygon of its four vertices. -/
theorem isDiagonalFlip_of_isGluedSide (hX : IsPolygonTriangulation v F X) {L : T.Lift S}
    (hL : Function.Injective (v L)) {s s' : T.Lift S × Fin 4} {a a' : Fin 4} (hs : s ∈ X)
    (hs' : s' ∈ X) (hne : a ≠ a') (hg : IsGluedSide v s (L, a)) (hg' : IsGluedSide v s' (L, a')) :
    IsDiagonalFlip (range (v L)) (sideVertices v '' X) (sideVertices v ''
      ((X \ {s, s'}) ∪ {x | x.1 = L ∧ x.2 ≠ a ∧ x.2 ≠ a'})) := by
  obtain ⟨b, b', hnd, hbb⟩ : ∃ b b', [b, b', a', a].Nodup ∧
      ∀ i, i = b ∨ i = b' ∨ i = a' ∨ i = a := by
    clear * - hne
    revert a a'
    decide +kernel
  have hside (i j k l : Fin 4) (h : [i, j, k, l].Nodup) :
      sideVertices v (L, l) = {v L i, v L j, v L k} := by
    have : ({x | x ≠ l} : Set (Fin 4)) = {i, j, k} := by
      ext x
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      clear * - h
      revert x i j k l
      decide +kernel
    rw [sideVertices, this, image_insert_eq, image_pair]
  have h1 : sideVertices v s = {v L b, v L b', v L a'} := hg.2.2.trans (hside _ _ _ _ hnd)
  have h2 : sideVertices v s' = {v L b, v L b', v L a} := hg'.2.2.trans (hside _ _ _ _ (by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
    tauto))
  have h3 : sideVertices v '' {x | x.1 = L ∧ x.2 ≠ a ∧ x.2 ≠ a'} =
      {{v L a', v L a, v L b}, {v L a', v L a, v L b'}} := by
    have : {x : T.Lift S × Fin 4 | x.1 = L ∧ x.2 ≠ a ∧ x.2 ≠ a'} = {(L, b'), (L, b)} := by
      ext ⟨K, i⟩
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, ← and_or_left]
      refine and_congr_right fun _ => ?_
      clear * - hnd
      revert i b b' a a'
      decide +kernel
    rw [this, image_pair, hside a' a b b' (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
        tauto), hside a' a b' b (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
        tauto)]
  refine ⟨v L b, v L b', v L a', v L a, (List.nodup_map_iff hL).2 hnd, ?_, h1 ▸ ⟨s, hs, rfl⟩,
    h2 ▸ ⟨s', hs', rfl⟩, ?_⟩
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      rcases hbb i with rfl | rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  · rw [image_union, h3, ← h1, ← h2, hX.2.1.image_sdiff_subset
      (insert_subset hs (singleton_subset_iff.2 hs')), image_pair]

/-- **A layered triangulation is a sequence of diagonal flips:** the triangulations of the polygon
on the two faces of the pillow are joined by triangulations `t i`, one more than there are
tetrahedra, and the tetrahedron number `i` stands for the flip from `t i` to `t (i + 1)` in the
polygon of its vertices. -/
theorem exists_flips {l : List (T.Lift S)} (h : IsLayered v F X l Y) :
    ∃ t : ℕ → Set (Set (OnePoint ℂ)), t 0 = sideVertices v '' X ∧
      t l.length = sideVertices v '' Y ∧
      (∀ i ≤ l.length, ∃ Z, IsPolygonTriangulation v F Z ∧ t i = sideVertices v '' Z) ∧
      ∀ (i : ℕ) (hi : i < l.length), IsDiagonalFlip (range (v l[i])) (t i) (t (i + 1)) := by
  induction h with
  | @nil X Y hX hY hXY =>
    refine ⟨fun _ => sideVertices v '' X, rfl, image_sideVertices_eq hX hY ?_,
      fun _ _ => ⟨X, hX, rfl⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨s', hs', hg⟩ := hXY s hs
    exact ⟨s', hs', hg.2.2.symm⟩
  | @cons X Y L l s s' a a' hX hs hs' hne hg hg' hl ih =>
    obtain ⟨t, h0, hlast, ht, hflip⟩ := ih
    obtain ⟨-, -, -, -, -, hL, -⟩ :=
      FurtherTheory.diagonals_cross (.cons hX hs hs' hne hg hg' hl) List.mem_cons_self
    refine ⟨fun i => Nat.casesOn i (sideVertices v '' X) t, rfl, hlast, fun i hi => ?_,
      fun i hi => ?_⟩
    · cases i with
      | zero => exact ⟨X, hX, rfl⟩
      | succ i => exact ht i (Nat.le_of_succ_le_succ hi)
    · cases i with
      | zero =>
        show IsDiagonalFlip (range (v L)) (sideVertices v '' X) (t 0)
        exact h0 ▸ isDiagonalFlip_of_isGluedSide hX hL hs hs' hne hg hg'
      | succ i => exact hflip i (Nat.lt_of_succ_lt_succ hi)

end Checks.ThreeDIndex

end

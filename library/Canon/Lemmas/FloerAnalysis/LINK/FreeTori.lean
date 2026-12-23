/-
The tuples of the tori of a diagram with a small free pair.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeInnerTimes
import Canon.Lemmas.FloerAnalysis.LINK.FreeProjectionDeriv
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckGeometry

/-!
# The tori of a small free pair

A tuple of a torus of the diagram with a small pair has one point on the small circle and the
others off the domain of the coordinate.  For a small factor it is in the region of one point near
the centre, not in that of two points in the disc, and the coordinate of the inner point is the
factor times a point of the circle of the plane.

## Main results

* `FloerAnalysis.Link.mem_innerRegion_of_cons`: one point near the centre.
* `FloerAnalysis.Link.circle_of_mem_torus`: the equations on the two tori.
* `FloerAnalysis.Link.freeGenerators_mem_innerRegion`: the generators.
-/

open Set Metric SymmetricProductSpace HeegaardFloer
open scoped Manifold

noncomputable section

namespace FloerAnalysis.Link

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c : BoundaryCoordinates X 1} {d : ℕ} {β : ℝ → ℝ} {ρ l : ℝ}

open Classical in
/-- A tuple with one point over `e` and the others off the domain: for a small factor it is only
in the second region, with inner coordinate `l e`. -/
theorem mem_innerRegion_of_cons (hc : (c.coord 0).target = ball 0 4) (hρ' : 2 * ρ ≤ 1)
    {e : ℂ} (he : ‖(l : ℂ) * e‖ < ρ) {r : Multiset X} (hr : ∀ a ∈ r, a ∉ (c.coord 0).source)
    {z : SymmetricProductSpace X (d + 1)} (hz : points z = freePoint c l e ::ₘ r) :
    z ∈ innerRegion c ρ ∧ z ∉ pairRegion c β ρ ∧ innerValue c ρ z = l * e := by
  have ht : (l : ℂ) * e ∈ (c.coord 0).target := by
    rw [hc, mem_ball_zero_iff]
    linarith
  have hcoord : c.coord 0 (freePoint c l e) = (l : ℂ) * e := (c.coord 0).right_inv ht
  have hin : freePoint c l e ∈ coordDisc c ρ :=
    ⟨(c.coord 0).map_target ht, by rw [mem_preimage, hcoord]; exact mem_ball_zero_iff.2 he⟩
  have hcount : ∀ R : ℝ, ρ ≤ R → (points z).countP (· ∈ coordDisc c R) = 1 := fun R hR => by
    rw [hz, Multiset.countP_cons_of_pos _ (coordDisc_mono c hR hin),
      Multiset.countP_eq_zero.2 fun a ha h => hr a ha h.1]
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt he
  set Θ := Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
    (disjoint_coordOuter_coordDisc c _)
  have hT : z ∈ Θ.target := (Stab.mem_splitChart_target_iff _ _ _).2
    ⟨fun a ha => by
      rw [hz, Multiset.mem_cons] at ha
      rcases ha with rfl | ha
      · exact Or.inr (coordDisc_mono c (by linarith) hin)
      · exact Or.inl (mem_coordOuter hc (by linarith) fun h => absurd h (hr a ha)),
    hcount _ (by linarith)⟩
  obtain ⟨-, -, hu⟩ := Stab.snd_splitChart_symm_spec _ _ _ hT
  have hsnd : (Θ.symm z).2 = freePoint c l e := (hu _ (by rw [hz]; exact Multiset.mem_cons_self _ _)
    (coordDisc_mono c (by linarith) hin)).symm
  refine ⟨⟨hT, ⟨mem_univ _, hsnd ▸ hin⟩⟩, fun hp => ?_, ?_⟩
  · obtain ⟨x, s, hzs, -, hx, -, -⟩ := hp
    have h2 : 2 ≤ (points z).countP (· ∈ coordDisc c 1) := by
      rw [hzs, Multiset.countP_add, Multiset.countP_eq_card.2 hx, card_points]
      omega
    rw [hcount 1 (by linarith)] at h2
    omega
  · show c.coord 0 (Θ.symm z).2 = _
    rw [hsnd, hcoord]

/-- A tuple of a torus with one more circle has a point on it and the others on the old ones. -/
theorem exists_cons_of_mem_torus {D : PointedDiagram} {b : Circle → D.Surface}
    {γ : Fin D.d → Circle → D.Surface} {S : Set D.Surface} (hγ : ∀ i s, γ i s ∉ S)
    {z : SymmetricProductSpace D.Surface (D.d + 1)}
    (hz : z ∈ torus (range ∘ (Fin.cons b γ : Fin (D.d + 1) → Circle → D.Surface))) :
    ∃ a ∈ range b, ∃ r : Multiset D.Surface, points z = a ::ₘ r ∧ ∀ w ∈ r, w ∉ S := by
  obtain ⟨p, hp, rfl⟩ := hz
  refine ⟨p 0, by simpa using hp 0, Multiset.map (fun i : Fin D.d => p i.succ) Finset.univ.val,
    ?_, ?_⟩
  · rw [points_mk, ← Fin.univ_val_map, Fin.univ_succ, Finset.cons_val, Multiset.map_cons,
      Finset.map_val, Multiset.map_map]
    rfl
  · intro w hw
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hw
    obtain ⟨s, hs⟩ : p i.succ ∈ range (γ i) := by simpa using hp i.succ
    exact hs ▸ hγ i s

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ : ℝ} {h : IsFreeScale τ l}

/-- The two circles of the plane are inside `‖e‖ ≤ 3 / τ + 3`. -/
theorem norm_le_of_mem_sphere (hτ : 0 < τ) (hτ1 : τ ≤ 1) {e : ℂ}
    (he : e ∈ sphere (-Complex.I / (τ : ℂ)) (lowerRadius τ) ∪
      sphere ((τ : ℂ) * Complex.I) (upperRadius τ)) : ‖e‖ ≤ 3 / τ + 3 := by
  have hs : Real.sqrt (1 + τ ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have h3 : 0 ≤ 3 / τ := by positivity
  rcases he with he | he <;> rw [mem_sphere, dist_eq_norm] at he
  · have hn : ‖-Complex.I / (τ : ℂ)‖ = 1 / τ := by simp [abs_of_pos hτ]
    have hr : lowerRadius τ ≤ 2 / τ := by
      rw [lowerRadius, abs_of_pos hτ]
      gcongr
    have h := norm_le_insert' e (-Complex.I / (τ : ℂ))
    have : 1 / τ + 2 / τ = 3 / τ := by ring
    linarith
  · have hn : ‖(τ : ℂ) * Complex.I‖ = τ := by simp [abs_of_pos hτ]
    have h := norm_le_insert' e ((τ : ℂ) * Complex.I)
    rw [upperRadius] at he
    linarith

/-- **The tori.**  Their tuples are only in the second region, with the inner coordinate over the
factor on the circle. -/
theorem circle_of_mem_torus (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hl : l * (3 / τ + 3) < ρ)
    (hρ' : 2 * ρ ≤ 1) {z : SymmetricProductSpace P.D.Surface (P.D.d + 1)} :
    (z ∈ torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower) →
      z ∈ innerRegion S.coord ρ ∧ z ∉ pairRegion S.coord β ρ ∧
        2 * (innerValue S.coord ρ z / l).im +
          τ * (Complex.normSq (innerValue S.coord ρ z / l) - 1) = 0) ∧
    (z ∈ torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper) →
      z ∈ innerRegion S.coord ρ ∧ z ∉ pairRegion S.coord β ρ ∧
        -(2 * τ) * (innerValue S.coord ρ z / l).im +
          1 * (Complex.normSq (innerValue S.coord ρ z / l) - 1) = 0) := by
  have hl0 := h.pos
  have hγ : (∀ i s, P.D.lower i s ∉ (S.coord.coord 0).source) ∧
      ∀ i s, P.D.upper i s ∉ (S.coord.coord 0).source :=
    ⟨fun i s hs => notMem_of_mem_source S.disjoint hs (Or.inl (Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩))),
      fun i s hs => notMem_of_mem_source S.disjoint hs (Or.inl (Or.inr (mem_iUnion.2 ⟨i, s, rfl⟩)))⟩
  have key : ∀ {e : ℂ} {r : Multiset P.D.Surface}, ‖e‖ ≤ 3 / τ + 3 →
      (∀ a ∈ r, a ∉ (S.coord.coord 0).source) → points z = freePoint S.coord l e ::ₘ r →
      z ∈ innerRegion S.coord ρ ∧ z ∉ pairRegion S.coord β ρ ∧
        innerValue S.coord ρ z / l = e := by
    intro e r he hr hz
    obtain ⟨h1, h2, h3⟩ := mem_innerRegion_of_cons (β := β) S.target hρ' (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le]
      exact (mul_le_mul_of_nonneg_left he hl0.le).trans_lt hl) hr hz
    exact ⟨h1, h2, by rw [h3]; field_simp [Complex.ofReal_ne_zero.2 hl0.ne']⟩
  constructor <;> intro hz
  · obtain ⟨a, ha, r, hpts, hr⟩ := exists_cons_of_mem_torus hγ.1 hz
    obtain ⟨e, he, rfl⟩ := (range_freeLower S.coord h).subset
      (show a ∈ range (freeLower S.coord τ l) from ha)
    obtain ⟨h1, h2, h3⟩ := key (norm_le_of_mem_sphere hτ hτ1 (Or.inl he)) hr hpts
    exact ⟨h1, h2, by rw [h3]; exact (mem_sphere_lower_iff hτ.ne').1 he⟩
  · obtain ⟨a, ha, r, hpts, hr⟩ := exists_cons_of_mem_torus hγ.2 hz
    obtain ⟨e, he, rfl⟩ := (range_freeUpper S.coord h).subset
      (show a ∈ range (freeUpper S.coord τ l) from ha)
    obtain ⟨h1, h2, h3⟩ := key (norm_le_of_mem_sphere hτ hτ1 (Or.inr he)) hr hpts
    refine ⟨h1, h2, ?_⟩
    rw [h3]
    linarith [(mem_sphere_upper_iff τ).1 he]

/-- The generators are in the second region. -/
theorem freeGenerators_mem_innerRegion (hl : l < ρ) (hρ' : 2 * ρ ≤ 1) (x : P.D.Generator)
    (a : Bool) :
    (freeGenerators S.target S.disjoint h (x, a) :
      SymmetricProductSpace P.D.Surface (P.D.d + 1)) ∈ innerRegion S.coord ρ ∧
    (∀ b ∈ points (x : SymmetricProductSpace P.D.Surface P.D.d), b ∉ (S.coord.coord 0).source) := by
  have hout : ∀ b ∈ points (x : SymmetricProductSpace P.D.Surface P.D.d),
      b ∉ (S.coord.coord 0).source := fun b hb hd => by
    obtain ⟨p, hp, hpx⟩ := x.2.1
    rw [← hpx] at hb
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hb
    exact notMem_of_mem_source S.disjoint hd (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hp i⟩)))
  refine ⟨(mem_innerRegion_of_cons (l := l) (β := fun _ => 0) (e := if a then -1 else 1)
    S.target hρ' ?_
    hout ?_).1, hout⟩
  · cases a <;> simp [abs_of_pos h.pos, hl]
  · rw [coe_freeGenerators, points_appendPoint]

end FloerAnalysis.Link

end

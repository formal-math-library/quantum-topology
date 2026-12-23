/-
No cycle of discs and triangles across the band of a slide, and the matching of a slide.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Potential

/-!
# The potential of a band

In a slide the new curves `c` follow the circles `b` and run there and back along a band, which
may cut the region that it crosses.  The band cuts the slid circle at two times, and values that
are constant off the three families change from one side of the band to the other by the change of
the passages of the edge on `c` between those times.  That is the change of the census: the points
of the edge's ends on the part of the slid circle between the two times.  Hence the discs of
`(a, c)` and the triangles of `(a, b, c)`, read at far points, form no cycle along the matching of
a slide.

## Main results

* `FarFloer.Signs.jump_sub_jump_of_census`: the change of the passages between two times of `c`.
* `FarFloer.Signs.not_transGen_self_of_band`: no cycle.
* `FarFloer.Signs.bijective_homology_of_band`: the same for one complex without levels.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.FlavourLevels
open scoped Polynomial

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {Q K w : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {s₀ : Fin d} {θ₁ θ₂ : ℝ}

/-- A triangle of `(a, b, c)` from `x` through `z` to `v`, or a disc of `(a, c)` from `x` to `v`,
jumps along `c` at two times off `a` and `b` by passages whose change is the census of `v` less
that of the other end of its edge on `c`. -/
theorem jump_sub_jump_of_census [Nonempty S] (ha : IsCurveFamily a) (hc : IsCurveFamily c)
    (hθ : c s₀ (Circle.exp θ₁) ∉ circleSet a ∪ circleSet b ∧
      c s₀ (Circle.exp θ₂) ∉ circleSet a ∪ circleSet b)
    {x v : SymmetricProductSpace S d} {κ κ' : ℤ} {f : S → ℤ}
    (hv : ∀ t : Fin d → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = v →
      windowCount θ₁ θ₂ (t s₀) = κ')
    (hf : (∃ z, IsTriangleDomain a b c x z v f ∧ ∀ t : Fin d → ℝ,
        SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = z →
          windowCount θ₁ θ₂ (t s₀) = κ) ∨
      (∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x v,
        IsDomain (range ∘ a) (range ∘ c) φ f) ∧ ∀ t : Fin d → ℝ,
        SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = x →
          windowCount θ₁ θ₂ (t s₀) = κ) :
    ∃ m n : ℤ, HasJump f (c s₀) θ₂ m ∧ HasJump f (c s₀) θ₁ n ∧ m - n = κ' - κ := by
  rcases hf with ⟨z, hf, hz⟩ | ⟨⟨φ, hf⟩, hx⟩
  · obtain ⟨s, t, hs, ht, hjump⟩ := hf.third
    exact ⟨_, _, hjump _ _ hθ.2, hjump _ _ hθ.1, by
      rw [crossCount_sub_crossCount, hv s hs, hz t ht]⟩
  · obtain ⟨-, -, s, t, -, -, hs, ht, -, hjump⟩ := exists_boundary_jumps ha hc hf
    have hoff : ∀ θ, c s₀ (Circle.exp θ) ∉ circleSet a ∪ circleSet b →
        ∀ j, c s₀ (Circle.exp θ) ∉ range (a j) := fun θ h j hj =>
      h (Or.inl (mem_iUnion.2 ⟨j, hj⟩))
    exact ⟨_, _, hjump _ _ (hoff _ hθ.2), hjump _ _ (hoff _ hθ.1), by
      rw [crossCount_sub_crossCount, hv s hs, hx t ht]⟩

variable {P : Type*} {sx tg : P → SymmetricProductSpace S d} {par par' : P → Fin d → ℝ}
  {κ : P → ℤ} {side : S → ℤ}

/-- **No cycle across a band.**  Pairs of ends sit alike in the windows and have one census, the
crossings tell them apart, and across the band the functions that are constant off the three
families change by `side` times the change of their jumps at the two times of the band.  Then the
non-negative discs and triangles between them form no cycle. -/
theorem not_transGen_self_of_band [Nonempty S] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hfar : IsWindowData a b Q K circ lo hi ch q) (hwQ : w ⊆ Q)
    (hcK : Disjoint (circleSet c) K) (hadm : IsAdmissibleDiagram univ a b w)
    (hθ : c s₀ (Circle.exp θ₁) ∉ circleSet a ∪ circleSet b ∧
      c s₀ (Circle.exp θ₂) ∉ circleSet a ∪ circleSet b)
    (hside : ∀ f : S → ℤ, (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
        ∀ u' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) u,
          f u' = f u) →
      ∀ m n : ℤ, HasJump f (c s₀) θ₂ m → HasJump f (c s₀) θ₁ n →
      ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
        f v - f u = (side v - side u) * (m - n))
    (hpar : ∀ i, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par i k))) = sx i)
    (hpar' : ∀ i, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par' i k))) = tg i)
    (hwin : ∀ i, ∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par' i (circ p)) = windowCount (lo p) (hi p) (par i (circ p)))
    (hκ : ∀ i, ∀ t : Fin d → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = tg i →
      windowCount θ₁ θ₂ (t s₀) = κ i)
    (hinj : ∀ i j, (∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par i (circ p)) = windowCount (lo p) (hi p) (par j (circ p))) →
        i = j)
    {r : P → P → Prop}
    (hr : ∀ i j, r i j → i ≠ j ∧ ∃ f : S → ℤ,
      ((∃ z, IsTriangleDomain a b c (sx i) z (tg j) f ∧ ∀ t : Fin d → ℝ,
          SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = z →
            windowCount θ₁ θ₂ (t s₀) = κ i) ∨
        (∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) (sx i) (tg j),
          IsDomain (range ∘ a) (range ∘ c) φ f) ∧ ∀ t : Fin d → ℝ,
          SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = sx i →
            windowCount θ₁ θ₂ (t s₀) = κ i) ∧
      (∀ v ∈ w, f v = 0) ∧ ∀ v ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f v)
    (i : P) : ¬ Relation.TransGen r i i := by
  refine not_transGen_self_of_windows ha hb hfar hwQ hadm (pos := par) (src := par) (tgt := par')
    (ν := fun i v => -side v * κ i) (fun _ _ _ => rfl) hwin hinj (fun i j hij => ?_) i
  obtain ⟨hne, f, hdom, hfw, hnn⟩ := hr i j hij
  obtain ⟨hconst, A, A', hA, hA', hjump⟩ := exists_jumps_of_isDomain_or ha hc hfar.disjoint hcK
    (hdom.imp (fun ⟨z, h, _⟩ => ⟨z, Or.inl h⟩) fun h => h.1)
  obtain ⟨m, n, hm, hn, hmn⟩ := jump_sub_jump_of_census ha hc hθ (hκ j) hdom
  have hcc : IsClosed (circleSet c) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (hc.continuous k)).isClosed
  refine ⟨hne, f, A, A', exp_eq_of_mk_eq ha (hA.trans (hpar i).symm),
    exp_eq_of_mk_eq ha (hA'.trans (hpar' j).symm), hfw,
    fun v hv => hnn v ⟨hfar.off hv, fun h => disjoint_left.1 hcK h (hfar.subset hv)⟩,
    fun u hu v hv huv => ?_, fun p hp => hfar.passage _ hcc hcK f hconst p hp _ _
      (hjump _ _ (hfar.ends p hp).2) (hjump _ _ (hfar.ends p hp).1)⟩
  rw [hside f hconst m n hm hn u hu v hv huv, hmn]
  ring

variable {R : Type*} [CommRing R] {X Y E : Type*} [Finite X] [Finite Y] [Finite E]

omit [Finite Y] in
/-- **A slide matched by units on one complex.**  The same for differentials without levels, as
those of balanced diagrams: the chain map is bijective in homology. -/
theorem bijective_homology_of_band [Nonempty S] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hfar : IsWindowData a b Q K circ lo hi ch q) (hwQ : w ⊆ Q)
    (hcK : Disjoint (circleSet c) K) (hadm : IsAdmissibleDiagram univ a b w)
    (hθ : c s₀ (Circle.exp θ₁) ∉ circleSet a ∪ circleSet b ∧
      c s₀ (Circle.exp θ₂) ∉ circleSet a ∪ circleSet b)
    (hside : ∀ f : S → ℤ, (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
        ∀ u' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) u,
          f u' = f u) →
      ∀ m n : ℤ, HasJump f (c s₀) θ₂ m → HasJump f (c s₀) θ₁ n →
      ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
        f v - f u = (side v - side u) * (m - n))
    (e : X ⊕ (E ⊕ E) ≃ Y) {pX : X → SymmetricProductSpace S d}
    {pY : Y → SymmetricProductSpace S d} {par par' : X ⊕ E → Fin d → ℝ} {κ : X ⊕ E → ℤ}
    (hpar : ∀ i, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par i k))) =
      Sum.elim pX (fun m => pY (e (.inr (.inl m)))) i)
    (hpar' : ∀ i, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par' i k))) =
      pY (e (Sum.map id Sum.inr i)))
    (hwin : ∀ i, ∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par' i (circ p)) = windowCount (lo p) (hi p) (par i (circ p)))
    (hκ : ∀ m, ∀ t : Fin d → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) =
      pY (e (.inr (.inl m))) → windowCount θ₁ θ₂ (t s₀) = κ (.inr m))
    (hκ' : ∀ i, ∀ t : Fin d → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) =
      pY (e (Sum.map id Sum.inr i)) → windowCount θ₁ θ₂ (t s₀) = κ i)
    (hinj : ∀ i j, (∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par i (circ p)) = windowCount (lo p) (hi p) (par j (circ p))) →
        i = j)
    {dX : (X →₀ R) →ₗ[R] (X →₀ R)} {dY : (Y →₀ R) →ₗ[R] (Y →₀ R)}
    {F : (X →₀ R) →ₗ[R] (Y →₀ R)} (hdX : dX ∘ₗ dX = 0) (hdY : dY ∘ₗ dY = 0)
    (hF : F ∘ₗ dX = dY ∘ₗ F) (unit : ∀ x, IsUnit (F (Finsupp.single x 1) (e (.inl x))))
    (unit' : ∀ m, IsUnit (dY (Finsupp.single (e (.inr (.inl m))) 1) (e (.inr (.inr m)))))
    (htri : ∀ x y, F (Finsupp.single x 1) y ≠ 0 →
      ∃ z f, IsTriangleDomain a b c (pX x) z (pY y) f ∧
        (∀ t : Fin d → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = z →
          windowCount θ₁ θ₂ (t s₀) = κ (.inl x)) ∧
        (∀ v ∈ w, f v = 0) ∧ ∀ v ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f v)
    (hdisc : ∀ y y', dY (Finsupp.single y 1) y' ≠ 0 →
      ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) (pY y) (pY y')) (f : S → ℤ),
        IsDomain (range ∘ a) (range ∘ c) φ f ∧ (∀ v ∈ w, f v = 0) ∧
        ∀ v ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f v) :
    (∀ z, dX z = 0 → F z ∈ LinearMap.range dY → z ∈ LinearMap.range dX) ∧
      ∀ z, dY z = 0 → ∃ z', dX z' = 0 ∧ z - F z' ∈ LinearMap.range dY :=
  bijective_homology_of_matching hdX hdY hF e unit unit'
    (not_transGen_self_of_band ha hb hc hfar hwQ hcK hadm hθ hside hpar hpar' hwin hκ' hinj
      fun i j h => ⟨h.1, by
        rcases i with x | m
        · obtain ⟨z, f, hdom, hz, hfw, hnn⟩ := htri _ _ h.2
          exact ⟨f, Or.inl ⟨z, hdom, hz⟩, hfw, hnn⟩
        · obtain ⟨φ, f, hdom, hfw, hnn⟩ := hdisc _ _ h.2
          exact ⟨f, Or.inr ⟨⟨φ, hdom⟩, hκ m⟩, hfw, hnn⟩⟩)

end FarFloer.Signs

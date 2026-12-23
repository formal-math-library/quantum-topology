/-
No cycle of discs and triangles beside a finger, and the matchings of a birth and of a death.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangular.Collapse
import Canon.Lemmas.FloerApplications.Signs.Triangular.LevelMatching
import Canon.Lemmas.FloerApplications.Signs.Triangular.SourceMatching
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps

/-!
# The potential of a finger

The curves `c` differ from a small translate of `b` by one finger across an arc of `a`, which has
a window of its own.  A finger may cut the region that it crosses, and then values that are
constant off the three families change from one side to the other by the change of the passages
across that window, so by the points of the two ends in it.  Hence the discs of `(a, c)` and the
triangles of `(a, b, c)` or of `(a, c, b)`, read at far points, form no cycle along the matching
of a birth or of a death.

## Main results

* `FarFloer.Signs.not_transGen_self_of_finger`: no cycle.
* `FarFloer.Signs.bijective_homology_of_finger`: the same for one complex without levels.
* `FarFloer.Signs.bijective_homology_of_finger_death`: the same for a death.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.FlavourLevels
open scoped Polynomial

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {Q K w : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

/-- A disc of `(a, c)` or a triangle of `(a, b, c)` has a function that is constant off the three
families and jumps along `a`, at the points of `K`, by the passages of its edge. -/
theorem exists_jumps_of_isDomain_or [Nonempty S] (ha : IsCurveFamily a) (hc : IsCurveFamily c)
    (hbK : Disjoint K (circleSet b)) (hcK : Disjoint (circleSet c) K)
    {x v : SymmetricProductSpace S d} {f : S → ℤ}
    (hf : (∃ y, IsTriangleDomain a b c x y v f ∨ IsTriangleDomain a c b x y v f) ∨
      ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x v,
        IsDomain (range ∘ a) (range ∘ c) φ f) :
    (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, ∀ u' ∈ connectedComponentIn
      ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) u, f u' = f u) ∧
    ∃ A A' : Fin d → ℝ, SymmetricProductSpace.mk (fun k => a k (Circle.exp (A k))) = x ∧
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (A' k))) = v ∧
      ∀ k θ, a k (Circle.exp θ) ∈ K → HasJump f (a k) θ (crossCount θ (A k) (A' k)) := by
  rcases hf with ⟨y, hf | hf⟩ | ⟨φ, hf⟩
  · obtain ⟨A, A', hA, hA', hjump⟩ := hf.lower
    exact ⟨hf.const, A, A', hA, hA', fun k θ hK => hjump k θ (not_or.2
      ⟨disjoint_left.1 hbK hK, fun h => disjoint_left.1 hcK h hK⟩)⟩
  · obtain ⟨A, A', hA, hA', hjump⟩ := hf.lower
    have e : (univ \ (circleSet a ∪ circleSet c)) \ circleSet b =
        (univ \ (circleSet a ∪ circleSet b)) \ circleSet c := by
      ext u
      simp only [mem_sdiff, mem_univ, true_and, mem_union]
      tauto
    exact ⟨e ▸ hf.const, A, A', hA, hA', fun k θ hK => hjump k θ (not_or.2
      ⟨fun h => disjoint_left.1 hcK h hK, disjoint_left.1 hbK hK⟩)⟩
  · have hclosed : ∀ {c' : Fin d → Circle → S}, IsCurveFamily c' → ∀ k, IsClosed (range (c' k)) :=
      fun hc' k => (isCompact_range (hc'.continuous k)).isClosed
    have hsub : (univ \ (circleSet a ∪ circleSet b)) \ circleSet c ⊆
        offCurves (range ∘ a) (range ∘ c) := fun u hu h =>
      h.elim (fun h => hu.1.2 (Or.inl h)) hu.2
    obtain ⟨s, t, -, -, hs, ht, -, -, hjump, -⟩ := exists_boundary_jumps ha hc hf
    exact ⟨fun u hu u' hu' => hf.eq_of_mem_connectedComponentIn (hclosed ha) (hclosed hc)
      (hsub hu) (connectedComponentIn_mono _ hsub hu'), s, t, hs, ht, fun k θ hK =>
      hjump k θ fun j h => disjoint_left.1 hcK (mem_iUnion.2 ⟨j, h⟩) hK⟩

variable {P : Type*} {sx tg : P → SymmetricProductSpace S d} {par par' : P → Fin d → ℝ}
  {k₀ : Fin d} {lo₀ hi₀ : ℝ} {side : S → ℤ}

/-- **No cycle beside a finger.**  Pairs of ends sit alike in the windows and in that of the
finger, the crossings tell them apart, and across the finger the functions that are constant off
the three families change by `side` times the change of their jumps at the ends of its window.
Then the non-negative discs and triangles between them form no cycle. -/
theorem not_transGen_self_of_finger [Nonempty S] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hfar : IsWindowData a b Q K circ lo hi ch q) (hwQ : w ⊆ Q)
    (hcK : Disjoint (circleSet c) K) (hadm : IsAdmissibleDiagram univ a b w)
    (hK₀ : a k₀ (Circle.exp lo₀) ∈ K ∧ a k₀ (Circle.exp hi₀) ∈ K)
    (hside : ∀ f : S → ℤ, (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
        ∀ u' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) u,
          f u' = f u) →
      ∀ m n : ℤ, HasJump f (a k₀) hi₀ m → HasJump f (a k₀) lo₀ n →
      ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
        f v - f u = (side v - side u) * (m - n))
    (hpar : ∀ i, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par i k))) = sx i)
    (hpar' : ∀ i, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par' i k))) = tg i)
    (hwin : ∀ i, ∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par' i (circ p)) = windowCount (lo p) (hi p) (par i (circ p)))
    (hwin₀ : ∀ i, windowCount lo₀ hi₀ (par' i k₀) = windowCount lo₀ hi₀ (par i k₀))
    (hinj : ∀ i j, (∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par i (circ p)) = windowCount (lo p) (hi p) (par j (circ p))) →
        i = j)
    {r : P → P → Prop}
    (hr : ∀ i j, r i j → i ≠ j ∧ ∃ f : S → ℤ, ((∃ y, IsTriangleDomain a b c (sx i) y (tg j) f ∨
          IsTriangleDomain a c b (sx i) y (tg j) f) ∨
        ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) (sx i) (tg j),
          IsDomain (range ∘ a) (range ∘ c) φ f) ∧
      (∀ v ∈ w, f v = 0) ∧ ∀ v ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f v)
    (i : P) : ¬ Relation.TransGen r i i := by
  refine not_transGen_self_of_windows ha hb hfar hwQ hadm (pos := par) (src := par) (tgt := par')
    (ν := fun i v => side v * windowCount lo₀ hi₀ (par i k₀)) (fun _ _ _ => rfl) hwin hinj
    (fun i j hij => ?_) i
  obtain ⟨hne, f, hdom, hfw, hnn⟩ := hr i j hij
  obtain ⟨hconst, A, A', hA, hA', hjump⟩ :=
    exists_jumps_of_isDomain_or ha hc hfar.disjoint hcK hdom
  have hAe := exp_eq_of_mk_eq ha (hA.trans (hpar i).symm)
  have hAe' := exp_eq_of_mk_eq ha (hA'.trans (hpar' j).symm)
  have hcc : IsClosed (circleSet c) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (hc.continuous k)).isClosed
  refine ⟨hne, f, A, A', hAe, hAe', hfw,
    fun v hv => hnn v ⟨hfar.off hv, fun h => disjoint_left.1 hcK h (hfar.subset hv)⟩,
    fun u hu v hv huv => ?_, fun p hp => hfar.passage _ hcc hcK f hconst p hp _ _
      (hjump _ _ (hfar.ends p hp).2) (hjump _ _ (hfar.ends p hp).1)⟩
  rw [hside f hconst _ _ (hjump _ _ hK₀.2) (hjump _ _ hK₀.1) u hu v hv huv,
    crossCount_sub_crossCount, windowCount_eq_of_exp_eq (hAe k₀),
    windowCount_eq_of_exp_eq (hAe' k₀), hwin₀ j]
  ring

variable {R : Type*} [CommRing R] {X Y E : Type*} [Finite X] [Finite Y] [Finite E]

omit [Finite Y] in
/-- **A birth matched by units on one complex.**  The same for differentials without levels, as
those of balanced diagrams: the chain map is bijective in homology. -/
theorem bijective_homology_of_finger [Nonempty S] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hfar : IsWindowData a b Q K circ lo hi ch q) (hwQ : w ⊆ Q)
    (hcK : Disjoint (circleSet c) K) (hadm : IsAdmissibleDiagram univ a b w)
    (hK₀ : a k₀ (Circle.exp lo₀) ∈ K ∧ a k₀ (Circle.exp hi₀) ∈ K)
    (hside : ∀ f : S → ℤ, (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
        ∀ u' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) u,
          f u' = f u) →
      ∀ m n : ℤ, HasJump f (a k₀) hi₀ m → HasJump f (a k₀) lo₀ n →
      ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
        f v - f u = (side v - side u) * (m - n))
    (e : X ⊕ (E ⊕ E) ≃ Y) {pX : X → SymmetricProductSpace S d}
    {pY : Y → SymmetricProductSpace S d} {par par' : X ⊕ E → Fin d → ℝ}
    (hpar : ∀ i, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par i k))) =
      Sum.elim pX (fun m => pY (e (.inr (.inl m)))) i)
    (hpar' : ∀ i, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par' i k))) =
      pY (e (Sum.map id Sum.inr i)))
    (hwin : ∀ i, ∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par' i (circ p)) = windowCount (lo p) (hi p) (par i (circ p)))
    (hwin₀ : ∀ i, windowCount lo₀ hi₀ (par' i k₀) = windowCount lo₀ hi₀ (par i k₀))
    (hinj : ∀ i j, (∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par i (circ p)) = windowCount (lo p) (hi p) (par j (circ p))) →
        i = j)
    {dX : (X →₀ R) →ₗ[R] (X →₀ R)} {dY : (Y →₀ R) →ₗ[R] (Y →₀ R)}
    {F : (X →₀ R) →ₗ[R] (Y →₀ R)} (hdX : dX ∘ₗ dX = 0) (hdY : dY ∘ₗ dY = 0)
    (hF : F ∘ₗ dX = dY ∘ₗ F) (unit : ∀ x, IsUnit (F (Finsupp.single x 1) (e (.inl x))))
    (unit' : ∀ m, IsUnit (dY (Finsupp.single (e (.inr (.inl m))) 1) (e (.inr (.inr m)))))
    (htri : ∀ x y, F (Finsupp.single x 1) y ≠ 0 →
      ∃ z f, IsTriangleDomain a b c (pX x) z (pY y) f ∧ (∀ v ∈ w, f v = 0) ∧
        ∀ v ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f v)
    (hdisc : ∀ y y', dY (Finsupp.single y 1) y' ≠ 0 →
      ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) (pY y) (pY y')) (f : S → ℤ),
        IsDomain (range ∘ a) (range ∘ c) φ f ∧ (∀ v ∈ w, f v = 0) ∧
        ∀ v ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f v) :
    (∀ z, dX z = 0 → F z ∈ LinearMap.range dY → z ∈ LinearMap.range dX) ∧
      ∀ z, dY z = 0 → ∃ z', dX z' = 0 ∧ z - F z' ∈ LinearMap.range dY :=
  bijective_homology_of_matching hdX hdY hF e unit unit'
    (not_transGen_self_of_finger ha hb hc hfar hwQ hcK hadm hK₀ hside hpar hpar' hwin hwin₀ hinj
      fun i j h => ⟨h.1, by
        rcases i with x | m
        · obtain ⟨z, f, hdom, hfw, hnn⟩ := htri _ _ h.2
          exact ⟨f, Or.inl ⟨z, Or.inl hdom⟩, hfw, hnn⟩
        · obtain ⟨φ, f, hdom, hfw, hnn⟩ := hdisc _ _ h.2
          exact ⟨f, Or.inr ⟨φ, hdom⟩, hfw, hnn⟩⟩)

omit [Finite Y] in
/-- **A death matched by units on one complex.**  The same for differentials without levels. -/
theorem bijective_homology_of_finger_death [Nonempty S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hfar : IsWindowData a b Q K circ lo hi ch q) (hwQ : w ⊆ Q)
    (hcK : Disjoint (circleSet c) K) (hadm : IsAdmissibleDiagram univ a b w)
    (hK₀ : a k₀ (Circle.exp lo₀) ∈ K ∧ a k₀ (Circle.exp hi₀) ∈ K)
    (hside : ∀ f : S → ℤ, (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
        ∀ u' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) u,
          f u' = f u) →
      ∀ m n : ℤ, HasJump f (a k₀) hi₀ m → HasJump f (a k₀) lo₀ n →
      ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
        f v - f u = (side v - side u) * (m - n))
    (e : X ⊕ (E ⊕ E) ≃ Y) {pX : X → SymmetricProductSpace S d}
    {pY : Y → SymmetricProductSpace S d} {par par' : X ⊕ E → Fin d → ℝ}
    (hpar : ∀ i, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par i k))) =
      pY (e (Sum.map id Sum.inl i)))
    (hpar' : ∀ i, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par' i k))) =
      Sum.elim pX (fun m => pY (e (.inr (.inr m)))) i)
    (hwin : ∀ i, ∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par' i (circ p)) = windowCount (lo p) (hi p) (par i (circ p)))
    (hwin₀ : ∀ i, windowCount lo₀ hi₀ (par' i k₀) = windowCount lo₀ hi₀ (par i k₀))
    (hinj : ∀ i j, (∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par i (circ p)) = windowCount (lo p) (hi p) (par j (circ p))) →
        i = j)
    {dX : (X →₀ R) →ₗ[R] (X →₀ R)} {dY : (Y →₀ R) →ₗ[R] (Y →₀ R)}
    {F : (Y →₀ R) →ₗ[R] (X →₀ R)} (hdY : dY ∘ₗ dY = 0) (hF : F ∘ₗ dY = dX ∘ₗ F)
    (unit : ∀ x, IsUnit (F (Finsupp.single (e (.inl x)) 1) x))
    (unit' : ∀ m, IsUnit (dY (Finsupp.single (e (.inr (.inl m))) 1) (e (.inr (.inr m)))))
    (htri : ∀ y x, F (Finsupp.single y 1) x ≠ 0 →
      ∃ z f, IsTriangleDomain a c b (pY y) z (pX x) f ∧ (∀ v ∈ w, f v = 0) ∧
        ∀ v ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f v)
    (hdisc : ∀ y y', dY (Finsupp.single y 1) y' ≠ 0 →
      ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) (pY y) (pY y')) (f : S → ℤ),
        IsDomain (range ∘ a) (range ∘ c) φ f ∧ (∀ v ∈ w, f v = 0) ∧
        ∀ v ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f v) :
    (∀ z, dY z = 0 → F z ∈ LinearMap.range dX → z ∈ LinearMap.range dY) ∧
      ∀ z, dX z = 0 → ∃ z', dY z' = 0 ∧ z - F z' ∈ LinearMap.range dX :=
  bijective_homology_of_sourceMatching hdY hF e unit unit'
    (not_transGen_self_of_finger ha hb hc hfar hwQ hcK hadm hK₀ hside hpar hpar' hwin hwin₀ hinj
      fun i j h => ⟨h.1, by
        rcases j with x | m
        · obtain ⟨z, f, hdom, hfw, hnn⟩ := htri _ _ h.2
          exact ⟨f, Or.inl ⟨z, Or.inr hdom⟩, hfw, hnn⟩
        · obtain ⟨φ, f, hdom, hfw, hnn⟩ := hdisc _ _ h.2
          exact ⟨f, Or.inr ⟨φ, hdom⟩, hfw, hnn⟩⟩)

end FarFloer.Signs

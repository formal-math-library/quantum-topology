/-
The triangle from a generator to its small translate on the regions at the crossings.
-/
import Canon.Lemmas.FloerAnalysis.HS.CrossedSmallTriangles
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegion

/-!
# The triangle from a generator to its translate

A generator of `(a, b)` is one crossing on each circle of `a` and one on each of `b`.  Let
disjoint regions of small translates start at these crossings, each meeting only its own circles
of `b` and `c`; strands of `a` may cross them.  For the complex structure one triangle then joins
the vertices of the regions in the classes with multiplicity zero outside them, and its index is
zero.

## Main results

* `FloerAnalysis.HS.exists_translateTriangle`: the triangle from a generator to its translate.
-/

noncomputable section

open Set Metric Function Filter Topology Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Real

namespace FloerAnalysis.HS

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- **The triangle from a generator to its translate.**  The `k`-th region starts on `a k` and
lies at the circles `π k` of `b` and `c`.  There is one triangle in the classes with multiplicity
zero at points `D` dense outside the regions and off the curves, and it has index zero. -/
theorem exists_translateTriangle {a b c : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (τ : Equiv.Perm (Fin d))
    {K E : Fin d → Set S} {Φ : Fin d → S → ℂ} {Ψ : Fin d → ℂ → S}
    {φ : Fin d → OpenPartialHomeomorph S ℂ}
    (hreg : ∀ k, IsTranslateRegion (circleSet a) (a k) (b (τ k)) (c (τ k)) (K k) (E k) (Φ k)
      (Ψ k) (φ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hother : ∀ k, ∀ z ∈ K k, z ∈ circleSet b ∪ circleSet c →
      z ∈ range (b (τ k)) ∪ range (c (τ k)))
    {x y v : SymmetricProductSpace S d} (hx : x = SymmetricProductSpace.mk fun k => Ψ k (-I))
    (hy : y = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hv : v = SymmetricProductSpace.mk fun k => Ψ k I)
    {D : Set S} (hDdense : (⋃ k, K k)ᶜ ⊆ closure D)
    (hDoff : ∀ p ∈ D, p ∉ circleSet a ∪ circleSet b ∪ circleSet c)
    (hDK : ∀ p ∈ D, ∀ k, p ∉ K k) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (h : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u),
      (∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z) ∧
      IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c)
        (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
          (torus (range ∘ c)) x y v) 0 ∧
      (∀ p ∈ D, IsTriangleMultiplicity p (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) x y v) 0) ∧
      {w | ∃ χ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v,
        (∀ p ∈ D, IsTriangleMultiplicity p χ 0) ∧
          w ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => StandardDisk.smulI 0) χ} = {u} := by
  choose σa σb σc La Lb Lc e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 using
    fun k => (hreg k).directions
  set A : Set S := ⋃ k, E k
  have hEK : ∀ k, E k ⊆ K k := fun k p hp => ((hreg k).side_subset hp).2
  have hown : ∀ k, ∀ z ∈ K k, z ∈ A → z ∈ E k := by
    intro k z hz hzA
    obtain ⟨l, hl⟩ := mem_iUnion.1 hzA
    obtain rfl : k = l := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) hz (hEK l hl)
    exact hl
  have hR : ∀ k, IsTriangleRegion (K k) A ((⋃ j, range (b j)) ∪ ⋃ j, range (c j)) (Φ k) (Ψ k) :=
    fun k =>
      { (hreg k).region with
        side_right := fun p hp hpA => (hreg k).region.side_right p hp (hown k p hp hpA)
        side_left := fun p hp hpB => (hreg k).region.side_left p hp (hother k p hp hpB) }
  have hI : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  have harg : ∀ z : ℂ, ‖z‖ = 1 → exp ((z.arg : ℝ) * I) = z := fun z hz => by
    have := norm_mul_exp_arg_mul_I z
    rwa [hz, ofReal_one, one_mul] at this
  have hperm : ∀ (p : Fin d → S) (C : Fin d → Set S), (∀ k, p k ∈ C (τ k)) →
      SymmetricProductSpace.mk p ∈ torus C :=
    fun p C hp => ⟨p ∘ τ.symm, fun i => by simpa using hp (τ.symm i),
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ, funext fun k => by simp⟩⟩
  have hπ := Real.pi_pos
  have hAt : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → ∀ k, Ψ k z ∈ range (a k) := fun z hz hre k =>
    ⟨_, (e1 k z.arg (abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre))).trans (by rw [harg z hz])⟩
  have hCt : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → ∀ k, Ψ k z ∈ range (c (τ k)) :=
    fun z hz hre him k => by
      obtain ⟨t, ht, het⟩ := mem_arc_of_re_nonpos hz hre
      rcases le_or_gt t π with htπ | htπ
      · exact ⟨_, (e2 k t ⟨ht.1, htπ⟩).trans (congrArg (Ψ k) het)⟩
      · have h1 : Real.sin t ≤ 0 := by
          rw [show t = t - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith)
        have h0 : z.im = 0 := le_antisymm (by rw [← het, (circlePoint_re_im t).2]; exact h1) him
        have hz1 : z = -1 := by
          have hn := Complex.sq_norm z
          rw [hz, normSq_apply, h0] at hn
          exact Complex.ext (by simp; nlinarith) (by simp [h0])
        have := e2 k π ⟨by linarith, le_rfl⟩
        rw [exp_pi_mul_I, ← hz1] at this
        exact ⟨_, this⟩
  have hBt : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → ∀ k, Ψ k z ∈ range (b (τ k)) :=
    fun z hz hre him k => by
      obtain ⟨t, ht, het⟩ := mem_arc_of_re_nonpos hz hre
      rcases le_or_gt π t with htπ | htπ
      · exact ⟨_, (e3 k t ⟨htπ, ht.2⟩).trans (congrArg (Ψ k) het)⟩
      · have h1 : 0 ≤ Real.sin t :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) htπ.le
        have h0 : z.im = 0 := le_antisymm him (by rw [← het, (circlePoint_re_im t).2]; exact h1)
        have hz1 : z = -1 := by
          have hn := Complex.sq_norm z
          rw [hz, normSq_apply, h0] at hn
          exact Complex.ext (by simp; nlinarith) (by simp [h0])
        have := e3 k π ⟨le_rfl, by linarith⟩
        rw [exp_pi_mul_I, ← hz1] at this
        exact ⟨_, this⟩
  have hAclosed : IsClosed A :=
    isClosed_iUnion_of_finite fun k => (hreg k).isCompact_side.isClosed
  have hrest : IsClosed (((⋃ j, range (a j)) ∩ ⋃ k, K k) \ A) := by
    have he : ((⋃ j, range (a j)) ∩ ⋃ k, K k) \ A = ⋃ k, (circleSet a ∩ K k) \ E k := by
      ext z
      constructor
      · rintro ⟨⟨hz, hk⟩, hzA⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 hk
        exact mem_iUnion.2 ⟨k, ⟨hz, hk⟩, fun h => hzA (mem_iUnion.2 ⟨k, h⟩)⟩
      · intro hz'
        obtain ⟨k, ⟨hz, hk⟩, hzE⟩ := mem_iUnion.1 hz'
        exact ⟨⟨hz, mem_iUnion.2 ⟨k, hk⟩⟩, fun h => hzE (hown k z hk h)⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun k => (hreg k).isClosed_rest
  obtain ⟨u, h, hu, hmult, huniq⟩ := setOf_crossedTriangle_eq (a := range ∘ a) (b := range ∘ b)
    (c := range ∘ c) hR (fun z h1 h2 => ⟨_, fun k => hAt z h1 h2 k, rfl⟩)
    (fun z h1 h2 h3 => hperm _ (range ∘ b) fun k => hBt z h1 h2 h3 k)
    (fun z h1 h2 h3 => hperm _ (range ∘ c) fun k => hCt z h1 h2 h3 k)
    (x := x) (y := y) (v := v) hx hy hv hdisj hAclosed hrest
    (fun k => mem_iUnion.2 ⟨k, (hreg k).vertex_mem⟩) hDdense
    (fun p hp hm => hDoff p hp (Or.inl (Or.inl hm)))
    (fun p hp hm => hDoff p hp (Or.inl (Or.inr hm))) (fun p hp hm => hDoff p hp (Or.inr hm)) hDK
  refine ⟨u, h, hu, ?_, hmult, huniq⟩
  exact isTriangleIndex_smallTriangle (α := a) (β := b) (γ := c) hR hdisj hu h
    (fun k => (hreg k).mem_maximalAtlas) (fun k => (hreg k).subset_source) ha hb hc 1 τ τ
    (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
    (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
    (fun t ht k => e1 k t ht) (fun t ht k => e2 k t ht) (fun t ht k => e3 k t ht) e4 e5 e6
    (fun t ht k => e7 k t ht) (fun t ht k => e8 k t ht) (fun t ht k => e9 k t ht)
    (mx := fun _ => 1) (my := fun _ => 0) (mv := fun _ => 1)
    (fun k => by simpa using e10 k) (fun k => by simpa using e11 k) (fun k => by simpa using e12 k)
    fun _ => rfl

end FloerAnalysis.HS

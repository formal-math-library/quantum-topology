/-
The triangle map with the top generator of a small translate is bijective on the associated graded.
-/
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleAssembly
import Canon.Lemmas.FloerAnalysis.HS.TranslateDomains
import Canon.Lemmas.FloerAnalysis.HS.TriangleNonneg
import Canon.Lemmas.FloerAnalysis.HS.Triangular
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergy
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMapLevels

/-!
# The map of a small translate

In a quadruple let the last family be a small translate of the second, so that the triangle
domains through `θ` have the properties of `HS.HasTranslateTriangles`.  When every generator is
sent to its translate with coefficient one, the triangle map with `θ` is bijective, and so is its
part that keeps compatible levels: its other entries lie on non-negative domains, which form no
cycle, and the diagonal keeps the level as its domain vanishes at the filtering points.

## Main results

* `FloerAnalysis.HS.exists_nonneg_domain_of_mem_triangleModuli`,
  `FloerAnalysis.HS.exists_nonneg_domain_of_mem_moduli`: the domain of a holomorphic triangle.
* `FloerAnalysis.HS.eq_of_rigid_translate`: the rigid triangles to the translate have one domain.
* `FloerAnalysis.HS.bijective_sameLevel_slot_of_translate`: bijectivity.
-/

noncomputable section

open Set Filter HeegaardFloer Manifold3
open scoped Manifold TensorProduct Topology

namespace FloerAnalysis.HS

/-- A holomorphic triangle of three families of a multi-diagram has a non-negative domain, which
gives all multiplicities of its class. -/
theorem exists_nonneg_domain_of_mem_triangleModuli {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)
    {i j l : Fin n}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {T : ℝ} {K : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) :
    ∃ f : D.Surface → ℤ, IsTriangleDomain (D.curve i) (D.curve j) (D.curve l) x y v f ∧
      (∀ p ∈ (univ \ (circleSet (D.curve i) ∪ circleSet (D.curve j))) \ circleSet (D.curve l),
        0 ≤ f p) ∧
      ∀ p, p ∉ circleSet (D.curve i) → p ∉ circleSet (D.curve j) → p ∉ circleSet (D.curve l) →
        ∀ m, IsTriangleMultiplicity p ψ m ↔ m = f p := by
  obtain ⟨hV, -, hB, -⟩ := Δ.data_conditions
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hcl : ∀ a, IsClosed (circleSet (D.curve a)) := fun a =>
    isClosed_iUnion_of_finite fun c =>
      (isCompact_range ((D.isCurveFamily_curve a).continuous c)).isClosed
  have hreg : ∀ p ∈ (univ \ (circleSet (D.curve i) ∪ circleSet (D.curve j))) \
      circleSet (D.curve l), (connectedComponentIn ((univ \ (circleSet (D.curve i) ∪
        circleSet (D.curve j))) \ circleSet (D.curve l)) p ∩ Δ.marked).Nonempty := by
    intro p hp
    obtain ⟨q, hqO, hq⟩ := D.dense_compl_curves.inter_open_nonempty _
      ((isOpen_univ.sdiff ((hcl i).union (hcl j))).sdiff (hcl l)).connectedComponentIn
      ⟨p, mem_connectedComponentIn hp⟩
    obtain ⟨m, hm, hmq⟩ := Δ.meetsEveryRegion q hq
    refine ⟨m, ?_, hm⟩
    rw [connectedComponentIn_eq hqO]
    refine connectedComponentIn_mono q (fun z hz => ?_) hmq
    have hoff : ∀ a, z ∉ circleSet (D.curve a) := fun a h => hz (mem_iUnion.2 ⟨a, h⟩)
    exact ⟨⟨trivial, fun h => h.elim (hoff i) (hoff j)⟩, hoff l⟩
  exact exists_nonneg_isTriangleDomain (B := Δ.marked)
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) hV hB
    (fun z hz => (hfam.2.1 z ⟨Metric.ball_subset_closedBall hz, fun hzv => by
      simp only [mem_insert_iff, mem_singleton_iff] at hzv
      rcases hzv with rfl | rfl | rfl <;> simp at hz⟩).1.2.2.1 0 (left_mem_Icc.2 zero_le_one))
    hreg hu

/-- A holomorphic triangle of three families of a multi-diagram in a class that avoids the
basepoints has a non-negative domain that vanishes there. -/
theorem exists_nonneg_domain_of_mem_moduli {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)
    {i j l : Fin n}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {T : ℝ} {K : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v} (hψ : IsWFreeTriangle D.w ψ)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) :
    ∃ f : D.Surface → ℤ, IsTriangleDomain (D.curve i) (D.curve j) (D.curve l) x y v f ∧
      (∀ p ∈ range D.w, f p = 0) ∧
      (∀ p ∈ (univ \ (circleSet (D.curve i) ∪ circleSet (D.curve j))) \ circleSet (D.curve l),
        0 ≤ f p) ∧
      ∀ p, p ∉ circleSet (D.curve i) → p ∉ circleSet (D.curve j) → p ∉ circleSet (D.curve l) →
        ∀ m, IsTriangleMultiplicity p ψ m ↔ m = f p := by
  obtain ⟨f, hf, hnn, hmult⟩ := exists_nonneg_domain_of_mem_triangleModuli Δ hfam hu
  refine ⟨f, hf, ?_, hnn, hmult⟩
  rintro _ ⟨m, rfl⟩
  exact (hψ m _).1 ((hmult _ (D.w_notMem m i) (D.w_notMem m j) (D.w_notMem m l) _).2 rfl)

variable {Q : MultiDiagram 4} (Δ : MultiAnalyticData Q)
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
  {T : ℝ}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
  {θ'' : Q.Generator 1 3} {E : Set Q.Surface} {e : Q.Generator 0 1 ≃ Q.Generator 0 3}

/-- An entry of the map with `θ''` is the parity of the rigid triangles. -/
theorem slot_single_apply (x : Q.Generator 0 1) (v : Q.Generator 0 3) :
    slot (tri Q K 0 1 3) θ'' (Finsupp.single x 1) v =
      ((rigidTriangles (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3) Q.w (K 0 1 3)
        x.1 θ''.1 v.1).ncard : ZMod 2) := by
  have : Finite ↥(torus (range ∘ Q.curve 0) ∩ torus (range ∘ Q.curve 3)) :=
    (Q.pair 0 3 (by decide)).finite_generator
  rw [slot, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  exact triangleMap_single_tmul_single_apply _ _ _ _ _ _ _ _

/-- **One domain to the translate.**  Where the domain `f₀` of a non-negative triangle from `x`
through `θ''` to the translate of `x` is given, all rigid triangles there have its
multiplicities. -/
theorem eq_of_rigid_translate
    (hfam : IsTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (K 0 1 3))
    (htr : HasTranslateTriangles (Q.curve 0) (Q.curve 1) (Q.curve 3) (range Q.w) E θ''.1 e)
    {x : Q.Generator 0 1} {f₀ : Q.Surface → ℤ}
    (hf₀ : IsTriangleDomain (Q.curve 0) (Q.curve 1) (Q.curve 3) x.1 θ''.1 (e x).1 f₀)
    (hw₀ : ∀ p ∈ range Q.w, f₀ p = 0)
    (hnn₀ : ∀ p ∈ (univ \ (circleSet (Q.curve 0) ∪ circleSet (Q.curve 1))) \ circleSet (Q.curve 3),
      0 ≤ f₀ p)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace Q.Surface Q.d)}
    (hu : u ∈ rigidTriangles (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3) Q.w
      (K 0 1 3) x.1 θ''.1 (e x).1) :
    ∃ ψ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
        (torus (range ∘ Q.curve 3)) x.1 θ''.1 (e x).1,
      u ∈ triangleModuli 𝓘(ℝ, Fin Q.d → ℂ) (K 0 1 3) ψ ∧ IsWFreeTriangle Q.w ψ ∧
      ∀ p ∈ (univ \ (circleSet (Q.curve 0) ∪ circleSet (Q.curve 1))) \ circleSet (Q.curve 3),
        IsTriangleMultiplicity p ψ (f₀ p) := by
  obtain ⟨ψ, hψ, -, hmem⟩ := hu
  obtain ⟨f, hf, hfw, hnn, hmult⟩ := exists_nonneg_domain_of_mem_moduli Δ hfam hψ hmem
  exact ⟨ψ, hmem, hψ, fun p hp => (hmult p (fun h => hp.1.2 (Or.inl h))
    (fun h => hp.1.2 (Or.inr h)) hp.2 _).2 (htr.unique x f f₀ hf hf₀ hfw hw₀ hnn hnn₀ p hp).symm⟩

/-- **The map of a small translate is bijective on the associated graded.**  It is enough that
each generator goes to its translate with coefficient one; the levels may be compatible ones for
points at which the small domains vanish. -/
theorem bijective_sameLevel_slot_of_translate
    (hfam : IsTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (K 0 1 3))
    (htr : HasTranslateTriangles (Q.curve 0) (Q.curve 1) (Q.curve 3) (range Q.w) E θ''.1 e)
    (hone : ∀ x, slot (tri Q K 0 1 3) θ'' (Finsupp.single x 1) (e x) = 1)
    {z : Finset Q.Surface} (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (Q.curve i c))
    (hzE : (z : Set Q.Surface) ⊆ E) {A : ∀ i j, Q.Generator i j → ℚ}
    (hA : Q.IsLevelSystem z A) :
    Function.Bijective (sameLevel (A 0 1) (fun v => A 0 3 v - A 1 3 θ'')
      (slot (tri Q K 0 1 3) θ'')) := by
  classical
  have : Finite (Q.Generator 0 1) := (Q.pair 0 1 (by decide)).finite_generator
  have hrigid : ∀ x v, slot (tri Q K 0 1 3) θ'' (Finsupp.single x 1) v ≠ 0 →
      ∃ f, IsTriangleDomain (Q.curve 0) (Q.curve 1) (Q.curve 3) x.1 θ''.1 v.1 f ∧
        (∀ p ∈ range Q.w, f p = 0) ∧
        (∀ p ∈ (univ \ (circleSet (Q.curve 0) ∪ circleSet (Q.curve 1))) \ circleSet (Q.curve 3),
          0 ≤ f p) ∧
        A 0 1 x + A 1 3 θ'' - A 0 3 v = ∑ p ∈ z, (f p : ℚ) := by
    intro x v h
    rw [slot_single_apply] at h
    obtain ⟨u, ψ, hψ, -, hu⟩ :=
      Set.nonempty_of_ncard_ne_zero fun h0 => h (by rw [h0, Nat.cast_zero])
    obtain ⟨f, hf, hfw, hnn, hmult⟩ := exists_nonneg_domain_of_mem_moduli Δ hfam hψ hu
    refine ⟨f, hf, hfw, hnn, hA.2 0 1 3 (by decide) (by decide) x θ'' v ψ hψ f fun p hp => ?_⟩
    have hoff : ∀ a, p ∉ circleSet (Q.curve a) := fun a h => hz p hp (mem_iUnion.2 ⟨a, h⟩)
    exact (hmult p (hoff 0) (hoff 1) (hoff 3) _).2 rfl
  have hdiag : ∀ x, A 0 3 (e x) - A 1 3 θ'' = A 0 1 x := by
    intro x
    obtain ⟨f, hf, hfw, hnn, hlev⟩ := hrigid x (e x) (by rw [hone]; exact one_ne_zero)
    rw [Finset.sum_eq_zero fun p hp => by
      rw [htr.vanish x f hf hfw hnn p (hzE hp), Int.cast_zero]] at hlev
    linarith
  refine bijective_of_acyclic e _ (fun x => ?_) fun x hx => htr.acyclic x
    (Relation.TransGen.mono (fun y y' hy => ?_) _ _ hx)
  · rw [projEntries_apply, if_pos (hdiag x), hone]
  · obtain ⟨f, hf, hfw, hnn, -⟩ := hrigid y (e y') (of_projEntries_ne_zero hy.2).2
    exact ⟨hy.1, f, hf, hfw, hnn⟩

end FloerAnalysis.HS

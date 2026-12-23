/-
The holomorphic triangle classes whose domain is a union of disjoint small triangles.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.HS.ImmersedChart
import Canon.Lemmas.FloerAnalysis.HS.ProductTriangleIndex
import Canon.Lemmas.FloerAnalysis.HS.TriangleProduct
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex

/-!
# The triangle on small triangles

Let `K 1, …, K d` be disjoint triangular regions whose sides lie on three families of curves, with
their conformal maps.  For the complex structure of the symmetric product there is exactly one
holomorphic triangle, over all classes, with the vertices of the regions and with multiplicity
zero at a dense set of points outside the regions and off the curves.

## Main results

* `FloerAnalysis.exists_smallTriangle`: the triangle and the multiplicities of its class.
* `FloerAnalysis.setOf_smallTriangle_eq`: it is the only one.
* `FloerAnalysis.isTriangleIndex_immersedTriangle`, `isTriangleIndex_smallTriangle`: index zero,
  for factors in immersed charts with separate images and for small triangles.
-/

open Set Metric Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {K : Fin d → Set S} {Φ : Fin d → S → ℂ} {Ψ : Fin d → ℂ → S}
  (hR : ∀ k, IsTriangleRegion (K k) (⋃ j, a j) ((⋃ j, b j) ∪ ⋃ j, c j) (Φ k) (Ψ k))
  (ha : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (mk fun k => Ψ k z) ∈ torus a)
  (hb : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (mk fun k => Ψ k z) ∈ torus b)
  (hc : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (mk fun k => Ψ k z) ∈ torus c)
  {x y v : SymmetricProductSpace S d} (hx : x = mk fun k => Ψ k (-I))
  (hy : y = mk fun k => Ψ k (-1)) (hv : v = mk fun k => Ψ k I)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The points of a tuple on a torus lie on the curves of its family. -/
theorem mem_iUnion_of_mem_points {γ : Fin d → Set S} {w : SymmetricProductSpace S d}
    (hw : w ∈ torus γ) {p : S} (hp : p ∈ points w) : p ∈ ⋃ j, γ j := by
  obtain ⟨q, hq, rfl⟩ := hw
  obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
  exact mem_iUnion.2 ⟨k, hq k⟩

include ha hb hc hx hy hv in
/-- **The triangle on small triangles.**  The product of the inverse conformal maps is a Whitney
triangle, holomorphic for the complex structure, and has multiplicity zero at every point outside
the regions, whatever sets the two kinds of sides of the regions lie on. -/
theorem exists_smallTriangle {A B : Set S} (hR : ∀ k, IsTriangleRegion (K k) A B (Φ k) (Ψ k)) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (h : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u),
      (∀ z, u z = mk fun k => Ψ k z) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => StandardDisk.smulI 0)
        (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus a) (torus b) (torus c) x y v) ∧
      ∀ p : S, (∀ k, p ∉ K k) → IsTriangleMultiplicity p
        (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus a) (torus b) (torus c) x y v) 0 := by
  obtain ⟨u, hu, hol⟩ := exists_productTriangle hR
  have h : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u := by
    refine ⟨fun z hz => by rw [hu, hz, hx], fun z hz => by rw [hu, hz, hy],
      fun z hz => by rw [hu, hz, hv], fun z h1 h2 => ?_, fun z h1 h2 h3 => ?_,
      fun z h1 h2 h3 => ?_⟩
    · rw [hu]; exact ha z h1 h2
    · rw [hu]; exact hb z h1 h2 h3
    · rw [hu]; exact hc z h1 h2 h3
  refine ⟨u, h, hu, ⟨h, rfl, hol.1, fun z hz => hol.2 z hz⟩, fun p hp => ⟨u, h, rfl, ?_⟩⟩
  refine ⟨∅, fun _ => 0, fun z hz => iff_of_false ?_ (Finset.notMem_empty z), by simp, by simp⟩
  rintro ⟨q, hq, k, rfl⟩
  have hmem : q k ∈ points (u ⟨z, hz⟩) := by
    rw [← show diskExtension u z = u ⟨z, hz⟩ from dif_pos hz, ← hq]
    exact mem_points_mk.2 ⟨k, rfl⟩
  rw [hu] at hmem
  obtain ⟨j, hj⟩ := mem_points_mk.1 hmem
  exact hp j (hj ▸ (hR j).inv_mapsTo hz)

variable (hdisj : Pairwise (Function.onFun Disjoint K)) {D : Set S}
  (hD : (⋃ k, K k)ᶜ ⊆ closure D) (hDa : ∀ p ∈ D, p ∉ (⋃ j, a j))
  (hDb : ∀ p ∈ D, p ∉ (⋃ j, b j)) (hDc : ∀ p ∈ D, p ∉ (⋃ j, c j))

include hDa hDb hDc in
/-- A holomorphic triangle in a class of multiplicity zero at a point off the curves avoids the
point everywhere. -/
theorem notMem_points_of_multiplicity_zero
    {ψ : TriangleClass (torus a) (torus b) (torus c) x y v}
    (hψ : ∀ p ∈ D, IsTriangleMultiplicity p ψ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => StandardDisk.smulI 0) ψ)
    (z : closedBall (0 : ℂ) 1) {p : S} (hp : p ∈ D) :
    p ∉ points (u z) := by
  obtain ⟨h, rfl, hsm, hhol⟩ := hu
  obtain ⟨w, hw, hcls, hn⟩ := hψ p hp
  have hhom := (Polygon.triangleClass_mk_eq_iff ⟨w, hw⟩ ⟨u, h⟩).1 hcls
  have hP : ∀ f, IsWhitneyTriangle (torus a) (torus b) (torus c) x y v f →
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
        f z ∉ SymmetricProductSpace.mk '' {q | ∃ k, q k = p} := by
    intro f hf z h1 hmem
    obtain ⟨q, ⟨k, hk⟩, hq⟩ := hmem
    have hpm : p ∈ points (f z) := by
      rw [← hq, ← hk]
      exact mem_points_mk.2 ⟨k, rfl⟩
    rcases le_total 0 (z : ℂ).re with h2 | h2
    · exact hDa p hp (mem_iUnion_of_mem_points (hf.2.2.2.1 z h1 h2) hpm)
    rcases le_total (z : ℂ).im 0 with h3 | h3
    · exact hDb p hp (mem_iUnion_of_mem_points (hf.2.2.2.2.1 z h1 h2 h3) hpm)
    · exact hDc p hp (mem_iUnion_of_mem_points (hf.2.2.2.2.2 z h1 h2 h3) hpm)
  have hmiss := (Polygon.nonneg_of_homotopicWith (J := fun _ => StandardDisk.smulI 0)
    isOpen_univ (subset_univ _) (fun _ _ _ _ _ => rfl) hsm (fun z hz _ => hhol z hz)
    hP hhom hn).2 rfl z
  intro hmem
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (u z)
  obtain ⟨k, hk⟩ := mem_points_mk.1 (hq.symm ▸ hmem)
  exact hmiss ⟨q, ⟨k, hk⟩, hq⟩

include hR hx hy hv hdisj hD hDa hDb hDc in
/-- **Uniqueness over all classes.**  A triangle, holomorphic for the complex structure, in a
class of multiplicity zero on the dense set `D` is the product triangle. -/
theorem eq_smallTriangle {ψ : TriangleClass (torus a) (torus b) (torus c) x y v}
    (hψ : ∀ p ∈ D, IsTriangleMultiplicity p ψ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => StandardDisk.smulI 0) ψ) (z) :
    u z = mk fun k => Ψ k z := by
  have havoid := fun (z : closedBall (0 : ℂ) 1) (_ : ‖(z : ℂ)‖ < 1) p (hp : p ∈ D) =>
    notMem_points_of_multiplicity_zero hDa hDb hDc hψ hu z hp
  obtain ⟨h, rfl, hsm, hhol⟩ := hu
  refine eq_productTriangle hR hdisj ⟨hsm, hhol⟩
    (fun z h1 h2 p hp => mem_iUnion_of_mem_points (h.2.2.2.1 z h1 h2) hp)
    (fun z h1 h2 p hp => ?_) (fun z hz => ?_) hD havoid z
  · rcases le_total (z : ℂ).im 0 with h3 | h3
    · exact Or.inl (mem_iUnion_of_mem_points (h.2.2.2.2.1 z h1 h2 h3) hp)
    · exact Or.inr (mem_iUnion_of_mem_points (h.2.2.2.2.2 z h1 h2 h3) hp)
  · rcases hz with hz | hz | hz
    · rw [h.1 z hz, hx, hz]
    · rw [h.2.1 z hz, hy, hz]
    · rw [h.2.2.1 z hz, hv, hz]

include hR ha hb hc hx hy hv hdisj hD hDa hDb hDc in
/-- **Exactly one triangle over all classes.**  For the complex structure the triangles in the
classes with multiplicity zero on `D` are one triangle. -/
theorem setOf_smallTriangle_eq (hDK : ∀ p ∈ D, ∀ k, p ∉ K k) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d), (∀ z, u z = mk fun k => Ψ k z) ∧
      {w | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
        (∀ p ∈ D, IsTriangleMultiplicity p ψ 0) ∧
          w ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => StandardDisk.smulI 0) ψ} = {u} := by
  obtain ⟨u, h, hu, hmem, hmult⟩ := exists_smallTriangle ha hb hc hx hy hv hR
  refine ⟨u, hu, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨_, fun p hp => hmult p (hDK p hp), hmem⟩, fun w hw => ?_⟩⟩
  obtain ⟨ψ, hψ, hwψ⟩ := hw
  exact ContinuousMap.ext fun z =>
    (eq_smallTriangle hR hx hy hv hdisj hD hDa hDb hDc hψ hwψ z).trans (hu z).symm

section Index

open HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily

variable {α β γ : Fin d → Circle → S} {φ : Fin d → OpenPartialHomeomorph S ℂ}
  {K' A B : Fin d → Set S} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {x' y' v' : SymmetricProductSpace S d}

/-- **The index of a product of immersed triangles is zero.**  The `k`-th factor is the map `h k`
of an immersed chart after a continuous `w k`, the factors have disjoint images, the directions of
the curves in the charts along the factors have the continuous arguments `La`, `Lb`, `Lc` along
the edges, and at the vertices `mx k`, `my k`, `mv k` half turns bring their differences into
`(0, π)`, with `mv k = mx k + my k` as for straight sides. -/
theorem isTriangleIndex_immersedTriangle {h : Fin d → ℂ → S} {O : Fin d → Set ℂ}
    {χ : Fin d → ℂ → OpenPartialHomeomorph S ℂ} {w : Fin d → ℂ → ℂ}
    (hχ : ∀ k, IsImmersedChart (h k) (O k) (χ k))
    (hwc : ∀ k, ContinuousOn (w k) (closedBall 0 1))
    (hwO : ∀ k, MapsTo (w k) (closedBall 0 1) (O k))
    (hdisj : Pairwise (Function.onFun Disjoint fun k => (h k ∘ w k) '' closedBall 0 1))
    (hu : ∀ z, u z = mk fun k => h k (w k z))
    (hW : IsWhitneyTriangle (torus fun k => range (α k)) (torus fun k => range (β k))
      (torus fun k => range (γ k)) x' y' v' u)
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (πa πb πc : Equiv.Perm (Fin d))
    {σa σb σc : ℝ → Fin d → Circle} {La Lb Lc : ℝ → Fin d → ℝ}
    (hσa : ∀ t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∀ k,
      α (πa k) (σa t k) = h k (w k (exp (t * I))))
    (hσc : ∀ t ∈ Icc (Real.pi / 2) Real.pi, ∀ k, γ (πc k) (σc t k) = h k (w k (exp (t * I))))
    (hσb : ∀ t ∈ Icc Real.pi (3 * Real.pi / 2), ∀ k,
      β (πb k) (σb t k) = h k (w k (exp (t * I))))
    (hLac : ∀ k, ContinuousOn (fun t => La t k) (Icc (-(Real.pi / 2)) (Real.pi / 2)))
    (hLcc : ∀ k, ContinuousOn (fun t => Lc t k) (Icc (Real.pi / 2) Real.pi))
    (hLbc : ∀ k, ContinuousOn (fun t => Lb t k) (Icc Real.pi (3 * Real.pi / 2)))
    (hLa : ∀ t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (α (πa k)) (σa t k)) =
        exp ((2 * La t k : ℝ) * I))
    (hLc : ∀ t ∈ Icc (Real.pi / 2) Real.pi, ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (γ (πc k)) (σc t k)) =
        exp ((2 * Lc t k : ℝ) * I))
    (hLb : ∀ t ∈ Icc Real.pi (3 * Real.pi / 2), ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (β (πb k)) (σb t k)) =
        exp ((2 * Lb t k : ℝ) * I))
    {mx my mv : Fin d → ℤ}
    (hmx : ∀ k, Lb (3 * Real.pi / 2) k - La (-(Real.pi / 2)) k + mx k * Real.pi ∈ Ioo 0 Real.pi)
    (hmy : ∀ k, Lc Real.pi k - Lb Real.pi k + my k * Real.pi ∈ Ioo 0 Real.pi)
    (hmv : ∀ k, Lc (Real.pi / 2) k - La (Real.pi / 2) k + mv k * Real.pi ∈ Ioo 0 Real.pi)
    (hm : ∀ k, mv k = mx k + my k) :
    IsTriangleIndex (fun k => range (α k)) (fun k => range (β k)) (fun k => range (γ k))
      (Quot.mk _ ⟨u, hW⟩) 0 := by
  have hext : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension u z = mk fun k => h k (w k z) :=
    fun z hz => (dif_pos hz).trans (hu _)
  obtain ⟨F, ϑa, ϑb, ϑc, Θx, Θy, Θv, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_turns_product (φ := fun z k => χ k (w k z)) (P := fun z k => h k (w k z))
      (fun k z hz => ((hχ k).continuousAt (hwO k hz)).comp_continuousWithinAt (hwc k z hz)) hext
      (fun z hz k => (hχ k).mem_maximalAtlas _ (hwO k hz))
      (fun z hz k => ((hχ k).mem_source (hwO k hz)).1)
      (fun z hz => Filter.eventually_all.2 fun k =>
        (hχ k).eventually_chart_eq (hwc k z hz) (hwO k) hz)
      (fun z hz i j hij => by
        by_contra hne
        exact disjoint_left.1 (hdisj hne) (mem_image_of_mem (h i ∘ w i) hz)
          ⟨z, hz, hij.symm⟩)
      hα hβ hγ πa πb πc hσa hσc hσb hLac hLcc hLbc hLa hLc hLb hmx hmy hmv
  have hI : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  rw [show diskExtension u (-I) = x' from (dif_pos (hI _ (by simp))).trans (hW.1 _ rfl)] at h5
  rw [show diskExtension u (-1) = y' from (dif_pos (hI _ (by simp))).trans (hW.2.1 _ rfl)] at h6
  rw [show diskExtension u I = v' from (dif_pos (hI _ (by simp))).trans (hW.2.2.1 _ rfl)] at h7
  refine ⟨u, hW, rfl, F, ϑa, ϑb, ϑc, Θx, Θy, Θv, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  rw [show (∑ k, (mv k - mx k - my k)) = 0 from
    Finset.sum_eq_zero fun k _ => by rw [hm k]; ring] at h8
  exact h8

/-- **The index of the triangle on small triangles is zero.**  The regions lie in the domains of
charts, the directions of the curves there have the continuous arguments `La`, `Lb`, `Lc` along
the edges, and at the vertices `mx k`, `my k`, `mv k` half turns bring their differences into
`(0, π)`, with `mv k = mx k + my k` as for straight sides. -/
theorem isTriangleIndex_smallTriangle (hR : ∀ k, IsTriangleRegion (K' k) (A k) (B k) (Φ k) (Ψ k))
    (hdisj : Pairwise (Function.onFun Disjoint K')) (hu : ∀ z, u z = mk fun k => Ψ k z)
    (h : IsWhitneyTriangle (torus fun k => range (α k)) (torus fun k => range (β k))
      (torus fun k => range (γ k)) x' y' v' u)
    (hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hK : ∀ k, K' k ⊆ (φ k).source)
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (πa πb πc : Equiv.Perm (Fin d))
    {σa σb σc : ℝ → Fin d → Circle} {La Lb Lc : ℝ → Fin d → ℝ}
    (hσa : ∀ t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∀ k, α (πa k) (σa t k) = Ψ k (exp (t * I)))
    (hσc : ∀ t ∈ Icc (Real.pi / 2) Real.pi, ∀ k, γ (πc k) (σc t k) = Ψ k (exp (t * I)))
    (hσb : ∀ t ∈ Icc Real.pi (3 * Real.pi / 2), ∀ k,
      β (πb k) (σb t k) = Ψ k (exp (t * I)))
    (hLac : ∀ k, ContinuousOn (fun t => La t k) (Icc (-(Real.pi / 2)) (Real.pi / 2)))
    (hLcc : ∀ k, ContinuousOn (fun t => Lc t k) (Icc (Real.pi / 2) Real.pi))
    (hLbc : ∀ k, ContinuousOn (fun t => Lb t k) (Icc Real.pi (3 * Real.pi / 2)))
    (hLa : ∀ t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∀ k,
      turn (chartVelocity (φ k) (α (πa k)) (σa t k)) = exp ((2 * La t k : ℝ) * I))
    (hLc : ∀ t ∈ Icc (Real.pi / 2) Real.pi, ∀ k,
      turn (chartVelocity (φ k) (γ (πc k)) (σc t k)) = exp ((2 * Lc t k : ℝ) * I))
    (hLb : ∀ t ∈ Icc Real.pi (3 * Real.pi / 2), ∀ k,
      turn (chartVelocity (φ k) (β (πb k)) (σb t k)) = exp ((2 * Lb t k : ℝ) * I))
    {mx my mv : Fin d → ℤ}
    (hmx : ∀ k, Lb (3 * Real.pi / 2) k - La (-(Real.pi / 2)) k + mx k * Real.pi ∈ Ioo 0 Real.pi)
    (hmy : ∀ k, Lc Real.pi k - Lb Real.pi k + my k * Real.pi ∈ Ioo 0 Real.pi)
    (hmv : ∀ k, Lc (Real.pi / 2) k - La (Real.pi / 2) k + mv k * Real.pi ∈ Ioo 0 Real.pi)
    (hm : ∀ k, mv k = mx k + my k) :
    IsTriangleIndex (fun k => range (α k)) (fun k => range (β k)) (fun k => range (γ k))
      (Quot.mk _ ⟨u, h⟩) 0 := by
  have hsrc : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ (φ k).source := fun k z hz =>
    hK k ((hR k).inv_mapsTo hz)
  have hback : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, (φ k).symm (φ k (Ψ k z)) = Ψ k z := fun k z hz =>
    (φ k).left_inv (hsrc k z hz)
  have he : ∀ k (t : ℝ), (φ k).symm (φ k (Ψ k (exp (t * I)))) = Ψ k (exp (t * I)) := fun k t =>
    hback k _ (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le)
  exact isTriangleIndex_immersedTriangle (w := fun k z => φ k (Ψ k z))
    (fun k => isImmersedChart_of_mem_maximalAtlas (hφ k))
    (fun k => (φ k).continuousOn.comp (hR k).inv_continuousOn (hsrc k))
    (fun k z hz => (φ k).map_source (hsrc k z hz))
    (fun i j hij => (hdisj hij).mono
      (image_subset_iff.2 fun z hz =>
        Eq.subst (motive := fun q => q ∈ K' i) (hback i z hz).symm ((hR i).inv_mapsTo hz))
      (image_subset_iff.2 fun z hz =>
        Eq.subst (motive := fun q => q ∈ K' j) (hback j z hz).symm ((hR j).inv_mapsTo hz)))
    (fun z => (hu z).trans (congrArg _ (funext fun k => (hback k z z.2).symm))) h hα hβ hγ πa πb πc
    (fun t ht k => (hσa t ht k).trans (he k t).symm)
    (fun t ht k => (hσc t ht k).trans (he k t).symm)
    (fun t ht k => (hσb t ht k).trans (he k t).symm) hLac hLcc hLbc hLa hLc hLb hmx hmy hmv hm

end Index

end FloerAnalysis

/-
Local changes of the number of intersections.
-/
import Canon.Lemmas.EmbeddedContact.Intersection.Count

/-!
# Local changes of the number of intersections

## Main results

* `EmbeddedContact.IsCount.add_local`: new intersections over finitely many points.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {u v : Parametrisation M}

/-- The sign of an intersection depends on the maps near the point only. -/
theorem intersectionSign_congr {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [TopologicalSpace D'] [ChartedSpace ℂ D'] {f : D → ℝ × M} {g g' : D' → ℝ × M} {z : D} {w : D'}
    (h : g =ᶠ[𝓝 w] g') : intersectionSign α f g z w = intersectionSign α f g' z w := by
  have h1 : ∀ h, pairDeriv g w h = pairDeriv g' w h := fun h' => Prod.ext
    (congrArg (fun T : ℂ →L[ℝ] ℝ => T h') (h.fun_comp Prod.fst).mfderiv_eq)
    (congrArg (fun T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T h') (h.fun_comp Prod.snd).mfderiv_eq)
  simp only [intersectionSign, h1]

/-- **A local change of the count**: when the surface `g` is changed to `g'` so that new
intersections arise over finitely many points only, the signs of these are added. -/
theorem IsCount.add_local {g g' : v.Domain → ℝ × M} {q : ℤ} (h : IsCount α u.map g q)
    {Z : Finset v.Domain} (hZ : ∀ w ∈ Z, w ∈ v.interior) {F : v.Domain → Finset u.Domain}
    (hF : ∀ w ∈ Z, ∀ z, z ∈ F w ↔ z ∈ u.interior ∧ u.map z = g' w) {s : v.Domain → ℤ}
    (hs : ∀ w ∈ Z, s w ≠ 0 ∧ ∀ z ∈ F w, intersectionSign α u.map g' z w = s w)
    (h' : ∀ z ∈ u.interior, ∀ w ∈ v.interior, u.map z = g' w → w ∈ Z ∨ g' =ᶠ[𝓝 w] g)
    (h₀ : ∀ z ∈ u.interior, ∀ w ∈ v.interior, u.map z = g w → w ∉ Z ∧ g' =ᶠ[𝓝 w] g) :
    IsCount α u.map g' (q + ∑ w ∈ Z, (F w).card * s w) := by
  classical
  obtain ⟨S, hS, hS0, rfl⟩ := h
  have hmem : ∀ r, r ∈ S ↔ r ∈ u.interior ×ˢ v.interior ∧ u.map r.1 = g r.2 := fun r => by
    rw [← Finset.mem_coe, hS]
    rfl
  let e : (Σ _ : v.Domain, u.Domain) ↪ u.Domain × v.Domain :=
    ⟨fun x => (x.2, x.1), fun x y h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Sigma.ext h2 (heq_of_eq h1)⟩
  let S' := (Z.sigma F).map e
  have hmem' : ∀ r, r ∈ S' ↔ r.2 ∈ Z ∧ r.1 ∈ F r.2 := fun r => by
    simp only [S', Finset.mem_map, Finset.mem_sigma]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · exact fun hr => ⟨⟨r.2, r.1⟩, hr, rfl⟩
  have hd : Disjoint S S' := Finset.disjoint_left.2 fun r hr hr' => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hmem r).1 hr
    exact (h₀ _ h1 _ h2 h3).1 ((hmem' r).1 hr').1
  have hsign : ∀ r ∈ S, intersectionSign α u.map g' r.1 r.2 = intersectionSign α u.map g r.1 r.2 :=
    fun r hr => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := (hmem r).1 hr
      exact intersectionSign_congr (h₀ _ h1 _ h2 h3).2
  refine ⟨S ∪ S', Set.ext fun r => ?_, fun r hr => ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_union, hmem, hmem']
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, h2⟩, h3.trans (h₀ _ h1 _ h2 h3).2.self_of_nhds.symm⟩
      · exact ⟨⟨((hF _ h1 _).1 h2).1, hZ _ h1⟩, ((hF _ h1 _).1 h2).2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hz : r.2 ∈ Z
      · exact .inr ⟨hz, (hF _ hz _).2 ⟨h1, h3⟩⟩
      · exact .inl ⟨⟨h1, h2⟩, h3.trans ((h' _ h1 _ h2 h3).resolve_left hz).self_of_nhds⟩
  · rcases Finset.mem_union.1 hr with hr | hr
    · rw [hsign r hr]
      exact hS0 r hr
    · obtain ⟨h1, h2⟩ := (hmem' r).1 hr
      rw [(hs _ h1).2 _ h2]
      exact (hs _ h1).1
  · rw [Finset.sum_union hd, Finset.sum_congr rfl hsign, Finset.sum_map, Finset.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    refine (Finset.sum_congr rfl fun z hz => (hs w hw).2 z hz).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]

end EmbeddedContact

/-
The signs of nodes.
-/
import Canon.Lemmas.BareCurves.EdgeDirections
import Canon.Lemmas.BareCurves.Linear.SpanningFields
import Canon.Lemmas.BareCurves.Linear.TangentLines
import Canon.Lemmas.BareCurves.Node.Directions
import Canon.Lemmas.Manifold.FieldExtension

/-!
# The signs of nodes

## Main results

* `BareCurves.IsHyperbolic.exists_hasBandSign`, `BareCurves.IsElliptic.exists_hasHoleSign`: each
  node has a sign.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J' : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)} {w : ℝ → u.carrier → X} {J : EndoField E X} [IsManifold 𝓘(ℝ, E) ∞ X]
  [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]

/-- Three independent vectors are a frame of one of the signs. -/
theorem exists_hasFrameSign (o : Manifold.Orientation (𝓡 3) M) (m : M) {x y z : R3}
    (h : LinearIndependent ℝ ![x, y, z]) : ∃ c, HasFrameSign o m x y z c := by
  have : Nonempty (Fin (Module.finrank ℝ R3)) := ⟨⟨0, by simp⟩⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) m) := inferInstanceAs (FiniteDimensional ℝ R3)
  let b : Module.Basis (Fin (Module.finrank ℝ R3)) ℝ R3 :=
    (o.toFun m).someBasis (Fintype.card_fin _)
  have hb : b.orientation = o.toFun m := (o.toFun m).someBasis_orientation (Fintype.card_fin _)
  have h1 := h.comp _ (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))).injective
  have hd : b.det (![x, y, z] ∘ finCongr finrank_euclideanSpace_fin) ≠ 0 := by
    have h2 := b.isUnit_det (basisOfLinearIndependentOfCardEqFinrank h1 (Fintype.card_fin _))
    rw [coe_basisOfLinearIndependentOfCardEqFinrank] at h2
    exact h2.ne_zero
  obtain hd | hd := hd.lt_or_gt
  · exact ⟨-1, b, hb, by simpa using hd⟩
  · exact ⟨1, b, hb, by simpa using hd⟩

variable {o : Manifold.Orientation (𝓡 3) M}

/-- A hyperbolic node has a sign. -/
theorem IsHyperbolic.exists_hasBandSign (hu : IsBorderedCurve J i u.toFun)
    (hw : IsMotion J' t₀ u w)
    (h : IsHyperbolic E t₀ u w) : ∃ c, HasBandSign E i o t₀ u w c := by
  obtain ⟨-, p, hp, q, hq, hpq, hpq', hli⟩ := h
  have h1 : u.toFun p = u.toFun q := (hpq' p q).2 (.inr rfl)
  obtain ⟨m, hm⟩ := u.mapsTo_boundary hp
  obtain ⟨x, hx⟩ := hu.exists_threefoldDeriv_eq hp hm
  obtain ⟨y, hy⟩ := hu.exists_threefoldDeriv_eq hq (hm.trans h1)
  have h2 {p : u.carrier} (hp : p ∈ (𝓡∂ 2).boundary u.carrier) (hm : i m = u.toFun p) :
      ∃ z : R3, (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m z) = velocity E (fun t => w t p) t₀ :=
    exists_mfderiv_eq_velocity hu.isSmoothEmbedding
      (hw.1.comp (contMDiff_id.prodMk contMDiff_const) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ _).contMDiffAt
      (hw.eventually_mem_range hp) (hm.trans (congrFun hw.2.1 p).symm)
  obtain ⟨z, hz⟩ := h2 hp hm
  obtain ⟨z', hz'⟩ := h2 hq (hm.trans h1)
  have h3 : (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (z - z')) =
      velocity E (fun t => w t p) t₀ - velocity E (fun t => w t q) t₀ := by
    rw [← hz, ← hz']
    exact map_sub (threefoldDeriv (E := E) i m) z z'
  obtain ⟨c, hc⟩ := exists_hasFrameSign o m (x := x) (y := y) (z := z - z')
    (.of_comp (threefoldDeriv (E := E) i m).toLinearMap (by
      convert hli using 1
      ext k
      fin_cases k
      exacts [hx, hy, h3]))
  exact ⟨c, p, hp, q, hq, hpq, m, x, y, z - z', hm, hm.trans h1, hx, hy, h3, hc⟩

/-- An elliptic node has a sign. -/
theorem IsElliptic.exists_hasHoleSign [FiniteDimensional ℝ E] (hu : IsBorderedCurve J i u.toFun)
    (h : IsElliptic E t₀ u w) : ∃ c, HasHoleSign J i o t₀ u w c := by
  obtain ⟨-, p, hp, hpL, hli⟩ := h
  obtain ⟨m, hm⟩ := (hpL p hp).2 rfl
  have hli := hli m hm
  set D := threefoldDeriv (E := E) i m
  set A := structureAt J (i m)
  obtain ⟨x, y, hxy⟩ := hu.exists_add_structureAt_eq m
    (curveDeriv u.toFun p (EuclideanSpace.single 1 1))
  obtain ⟨x', z, hz⟩ := hu.exists_add_structureAt_eq m (velocity E (fun t => w t p) t₀)
  have h0 : curveDeriv (E := E) u.toFun p (EuclideanSpace.single 0 1) = A (D x) - D y := by
    have h1 := hu.isHolomorphic p (EuclideanSpace.single 1 1)
    rw [show turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 by
      ext k; fin_cases k <;> simp [turn], ← hm, ← hxy, map_add,
      structureAt_structureAt hu.isAlmostComplexStructure] at h1
    rw [h1, sub_eq_add_neg]
  have hR : LinearIndependent ℝ ![x, y, z] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    rw [Fin.sum_univ_three] at hg
    set v : R3 := g 1 • x + g 2 • x' - g 0 • y
    have hv : D v = v 0 • D (EuclideanSpace.single 0 1) + v 1 • D (EuclideanSpace.single 1 1) +
        v 2 • D (EuclideanSpace.single 2 1) := by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      congr 1
      ext k
      fin_cases k <;> simp
    have h1 : g 0 • (A (D x) - D y) + g 1 • (D x + A (D y)) + g 2 • (D x' + A (D z)) = D v := by
      have h2 := congrArg (fun a => A (D a)) hg
      simp only [Matrix.cons_val, map_add, map_smul, map_zero] at h2
      calc
        _ = g 0 • A (D x) + g 1 • A (D y) + g 2 • A (D z) +
            (g 1 • D x + g 2 • D x' - g 0 • D y) := by module
        _ = D v := by rw [h2, zero_add, map_sub, map_add, map_smul, map_smul, map_smul]
    have h2 := Fintype.linearIndependent_iff.1 hli ![g 0, g 1, -v 0, -v 1, -v 2, g 2] (by
      rw [← h0, hxy, hz, hv] at h1
      rw [Fin.sum_univ_six]
      simp only [Matrix.cons_val]
      rw [← sub_eq_zero] at h1
      refine Eq.trans ?_ h1
      change g 0 • curveDeriv (E := E) u.toFun p _ + g 1 • curveDeriv (E := E) u.toFun p _ +
        -v 0 • D _ + -v 1 • D _ + -v 2 • D _ + _ = _
      module)
    intro k
    fin_cases k
    exacts [h2 0, h2 1, h2 5]
  obtain ⟨c, hc⟩ := exists_hasFrameSign o m hR
  refine ⟨closedSign p * c, p, hp, m, x, y, x', z, hm, hxy.symm, hz.symm, ?_⟩
  rwa [← mul_assoc, Int.units_mul_self, one_mul]

end BareCurves

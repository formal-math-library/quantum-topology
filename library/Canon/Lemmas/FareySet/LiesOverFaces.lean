import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Lemmas.FareySet.SurfaceQuotient

/-!
# Triangles placed on a lifted triangulation

Let `U` be an ideal triangulation on a Farey set and let finitely many triangles have their sides
labelled by the edges of `U`. Give every triangle three cusps, counterclockwise, so that each side
joins the ends of a lift of its label, so that two sides with one label are translates of each
other with reversed ends, and so that every inner edge is two sides. Then the corners of `U`
modulo the group are exactly the sides of the triangles, that is, `U` lies over the labelling
(`FareySet.IdealTriangulation.LiesOver`).

## Main results

* `FareySet.IdealTriangulation.liesOver_of_vertices`.
-/

namespace FareySet

namespace IdealTriangulation

variable {C G ι F : Type*} [Group G] [CircularOrder C] [MulAction G C]
  {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

/-- Triangles with counterclockwise cusps at their vertices, sides on lifts of their labels,
equally labelled sides reversed translates of each other and every inner edge on two sides: the
triangulation lies over the labelling. -/
theorem liesOver_of_vertices (U : IdealTriangulation G p cusp ι) (side : F → Fin 3 → ι)
    (v : F → Fin 3 → C) (hsbtw : ∀ f k, sbtw (v f k) (v f (k + 1)) (v f (k + 2)))
    (hlab : ∀ f k, U.label s(v f k, v f (k + 1)) = some (side f k))
    (hglue : ∀ f k f' k', (f, k) ≠ (f', k') → side f k = side f' k' →
      ∃ g : G, g • v f k = v f' (k' + 1) ∧ g • v f (k + 1) = v f' k')
    (htwo : ∀ f k, U.IsInnerEdge (side f k) →
      ∃ c : F × Fin 3, c ≠ (f, k) ∧ side c.1 c.2 = side f k)
    (hsurj : ∀ i, ∃ f k, side f k = i) :
    LiesOver G U.label side := by
  classical
  have := U.isFareyAction
  obtain ⟨i₀⟩ := U.nonempty_index
  obtain ⟨f₀, k₀, -⟩ := hsurj i₀
  -- the corner placed at a side
  let ψ : F × Fin 3 → C × C × C := fun c => (v c.1 c.2, v c.1 (c.2 + 1), v c.1 (c.2 + 2))
  have e2 : ∀ k : Fin 3, k + 1 + 1 = k + 2 := fun k => by fin_cases k <;> rfl
  have e3 : ∀ k : Fin 3, k + 1 + 2 = k := fun k => by fin_cases k <;> rfl
  have e4 : ∀ k : Fin 3, k + 2 + 1 = k := fun k => by fin_cases k <;> rfl
  have hedge : ∀ f k, U.IsEdge s(v f k, v f (k + 1)) := fun f k =>
    U.isEdge_of_label_eq_some (hlab f k)
  have hψ : ∀ f k, (v f k, v f (k + 1), v f (k + 2)) ∈ U.faceCorners := by
    intro f k
    rw [mem_faceCorners_iff]
    refine ⟨hsbtw f k, hedge f k, ?_, ?_⟩
    · simpa [e2] using hedge f (k + 1)
    · simpa [e4] using hedge f (k + 2)
  have hcor : ∀ a b d : C, IsCorner U.label a b d ↔ (a, b, d) ∈ U.faceCorners := fun a b d => by
    rw [mem_faceCorners_iff]
    rfl
  -- different sides are not translates
  have hinj : ∀ c c' (g : G), g • ψ c = ψ c' → c = c' := by
    intro c c' g hg
    simp only [ψ, Prod.smul_mk, Prod.mk.injEq] at hg
    obtain ⟨g1, g2, -⟩ := hg
    by_contra hne
    have hside : side c.1 c.2 = side c'.1 c'.2 := by
      have h := hlab c'.1 c'.2
      rw [← g1, ← g2, U.label_smul_mk, hlab] at h
      exact Option.some_injective _ h
    obtain ⟨g', g1', g2'⟩ := hglue c.1 c.2 c'.1 c'.2 hne hside
    refine (hedge c'.1 c'.2).ne (eq_of_smul_eq_of_smul_eq (g := g' * g⁻¹) ?_ ?_)
    · rw [mul_smul, ← g1, inv_smul_smul, g1']
    · rw [mul_smul, ← g2, inv_smul_smul, g2']
  -- every corner is the translate of a placed one
  have hsurjψ : ∀ a b d, (a, b, d) ∈ U.faceCorners → ∃ c, ∃ g : G, g • ψ c = (a, b, d) := by
    intro a b d h
    obtain ⟨hs, hab, -, -⟩ := U.mem_faceCorners_iff.mp h
    obtain ⟨i, hi⟩ := U.isEdge_iff_exists.mp hab
    obtain ⟨f, k, rfl⟩ := hsurj i
    have key : ∀ f' k', (∃ g : G, g • v f' k' = a ∧ g • v f' (k' + 1) = b) →
        ∃ g : G, g • ψ (f', k') = (a, b, d) := by
      rintro f' k' ⟨g, ga, gb⟩
      refine ⟨g, ?_⟩
      have h1 : g • ψ (f', k') ∈ U.faceCorners := (U.smul_mem_faceCorners_iff g).mpr (hψ f' k')
      simp only [ψ, Prod.smul_mk, ga, gb] at h1 ⊢
      rw [U.eq_of_mem_faceCorners h1 h]
    obtain ⟨g, ⟨ga, gb⟩ | ⟨gb, ga⟩⟩ := U.exists_smul_eq_mk (hlab f k) hi
    · exact ⟨(f, k), key f k ⟨g, ga, gb⟩⟩
    -- the lift at this side runs from `b` to `a`: both faces along it exist
    have hba : (b, a, g • v f (k + 2)) ∈ U.faceCorners := by
      have h1 := (U.smul_mem_faceCorners_iff g).mpr (hψ f k)
      simpa only [Prod.smul_mk, ga, gb] using h1
    have hinner : U.IsInnerEdge (side f k) := by
      intro a' b' h'
      obtain ⟨g', ⟨ga', gb'⟩ | ⟨gb', ga'⟩⟩ := U.exists_smul_eq_mk hi h'
      · refine ⟨g' • g • v f (k + 2), ?_⟩
        rw [← ga', ← gb', sbtw_smul_iff]
        exact (U.mem_faceCorners_iff.mp hba).1.cyclic_left
      · refine ⟨g' • d, ?_⟩
        rw [← ga', ← gb', sbtw_smul_iff]
        exact hs.cyclic_left
    obtain ⟨c, hne, hc⟩ := htwo f k hinner
    obtain ⟨g', g1, g2⟩ := hglue f k c.1 c.2 (Ne.symm hne) hc.symm
    exact ⟨c, key c.1 c.2 ⟨g * g'⁻¹, by rw [mul_smul, ← g2, inv_smul_smul, ga],
      by rw [mul_smul, ← g1, inv_smul_smul, gb]⟩⟩
  let π : C × C × C → F × Fin 3 := fun q =>
    if h : ∃ c, ∃ g : G, g • ψ c = q then h.choose else (f₀, k₀)
  have hπ : ∀ c (g : G), π (g • ψ c) = c := by
    intro c g
    have h : ∃ c', ∃ g' : G, g' • ψ c' = g • ψ c := ⟨c, g, rfl⟩
    simp only [π, dif_pos h]
    obtain ⟨g', hg'⟩ := h.choose_spec
    exact hinj _ _ (g⁻¹ * g') (by rw [mul_smul, hg', inv_smul_smul])
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · intro a b d h
    obtain ⟨c, g, hg⟩ := hsurjψ a b d ((hcor a b d).mp h)
    rw [← hg, hπ]
    simp only [ψ, Prod.smul_mk, Prod.mk.injEq] at hg
    obtain ⟨ga, gb, -⟩ := hg
    rw [← ga, ← gb, U.label_smul_mk, hlab]
  · intro a b d h
    obtain ⟨c, g, hg⟩ := hsurjψ a b d ((hcor a b d).mp h)
    rw [← hg, hπ]
    simp only [ψ, Prod.smul_mk, Prod.mk.injEq] at hg
    obtain ⟨ga, gb, gd⟩ := hg
    have h' : g • ψ (c.1, c.2 + 1) = (b, d, a) := by
      simp only [ψ, Prod.smul_mk, e2, e3, ga, gb, gd]
    rw [← h', hπ]
  · intro c
    exact ⟨_, _, _, (hcor _ _ _).mpr (hψ c.1 c.2), by simpa using hπ c 1⟩
  · intro a b d a' b' d' h h'
    obtain ⟨c, g, hg⟩ := hsurjψ a b d ((hcor a b d).mp h)
    obtain ⟨c', g', hg'⟩ := hsurjψ a' b' d' ((hcor a' b' d').mp h')
    rw [← hg, ← hg', hπ, hπ]
    constructor
    · rintro rfl
      exact ⟨g' * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩
    · rintro ⟨k, hk⟩
      exact hinj _ _ (g'⁻¹ * (k * g)) (by rw [mul_smul, mul_smul, hk, inv_smul_smul])

end IdealTriangulation

end FareySet

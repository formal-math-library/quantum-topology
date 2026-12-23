/-
Simplices as cells, and cells as combinatorial manifolds.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cell
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.SphereLinks
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Boundary

/-!
# Simplices as cells

The standard simplex is the cone from its centre over its proper faces, so it is a cell bounded by
them; and they form its boundary.  So cells are combinatorial manifolds with boundary and
combinatorial balls are cells bounded by their boundary complexes.

## Main results

* `Canon.ShadowRow.isPLCell_faceComplex`: the simplex.
* `Canon.ShadowRow.isCombinatorialManifoldWithBoundary_of_isPLCell`: cells.
* `Canon.ShadowRow.isPLCell_of_isCombinatorialBall`: balls.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends HandleCalculus
open StandardSimplex (verts affineIndependent_verts)

namespace Canon.ShadowRow

/-- The points of the standard simplex. -/
theorem mem_convexHull_verts {n : ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ convexHull ℝ (verts n : Set (Fin (n + 1) → ℝ)) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  have : (verts n : Set (Fin (n + 1) → ℝ)) = range fun i j : Fin (n + 1) ↦
      if i = j then (1 : ℝ) else 0 := by
    rw [verts, Finset.coe_image, Finset.coe_univ, image_univ]
    congr 1
    ext i j
    simp [Pi.single_apply, eq_comm]
  rw [this, convexHull_basis_eq_stdSimplex]
  rfl

/-- The points of the proper faces are those with a coordinate zero. -/
theorem mem_space_properFaceComplex_verts {n : ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ (properFaceComplex (verts n) (affineIndependent_verts n)).space ↔
      x ∈ convexHull ℝ (verts n : Set (Fin (n + 1) → ℝ)) ∧ ∃ i, x i = 0 := by
  classical
  rw [mem_space_properFaceComplex]
  constructor
  · rintro ⟨v, hv, hx⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    refine ⟨convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)) hx, i, ?_⟩
    refine convexHull_min (fun y hy ↦ ?_)
      (convex_hyperplane (f := fun z : Fin (n + 1) → ℝ ↦ z i) (r := (0 : ℝ))
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩) hx
    obtain ⟨hne, hy⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hy)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact Pi.single_eq_of_ne (fun h ↦ hne (by subst h; rfl)) 1
  · rintro ⟨hx, i, hi⟩
    obtain ⟨hnn, hsum⟩ := mem_convexHull_verts.1 hx
    refine ⟨Pi.single i 1, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    have hmem : ∀ j ∈ Finset.univ.erase i, (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) ∈
        convexHull ℝ (((verts n).erase (Pi.single i 1) : Finset _) : Set (Fin (n + 1) → ℝ)) :=
      fun j hj ↦ subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_erase.2
        ⟨fun h ↦ (Finset.mem_erase.1 hj).1 (by
          simpa [Pi.single_apply, eq_comm] using congrFun h i),
          Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))
    have h1 : ∑ j ∈ Finset.univ.erase i, x j = 1 := by
      rwa [Finset.sum_erase _ hi]
    have := (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hnn j) h1 hmem
    rwa [Finset.sum_erase _ (by rw [hi, zero_smul]), ← pi_eq_sum_univ' x] at this

/-- The simplex is a cell bounded by its proper faces. -/
theorem isPLCell_faceComplex (n : ℕ) :
    IsPLCell n (faceComplex (verts (n + 1)) (affineIndependent_verts (n + 1))).space
      (properFaceComplex (verts (n + 1)) (affineIndependent_verts (n + 1))).space := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_bijOn_plSphere finite_properFaceComplex
    (isCombinatorialSphere_properFaceComplex (affineIndependent_verts (n + 1))
      (card_verts (n + 1)) : (properFaceComplex _ _).IsCombinatorialSphere n)
  set d : ℝ := n + 2
  have hd : 0 < d := by positivity
  let a : Fin (n + 2) → ℝ := fun _ ↦ d⁻¹
  have hsum : ∑ i, a i = 1 := by simp [a, d]; field_simp
  have haS : a ∈ convexHull ℝ (verts (n + 1) : Set (Fin (n + 2) → ℝ)) :=
    mem_convexHull_verts.2 ⟨fun _ ↦ by positivity, hsum⟩
  have hcone : (faceComplex (verts (n + 1)) (affineIndependent_verts (n + 1))).space =
      coneOver a (properFaceComplex (verts (n + 1)) (affineIndependent_verts (n + 1))).space := by
    rw [space_faceComplex]
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨hnn, hx1⟩ := mem_convexHull_verts.1 hx
      obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
      have hle : d * x i ≤ 1 := by
        have := Finset.card_nsmul_le_sum Finset.univ x (x i) hi
        rw [hx1, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at this
        simpa [d, add_assoc, one_add_one_eq_two] using this
      rcases hle.eq_or_lt with he | hlt
      · obtain ⟨y, hy⟩ : (properFaceComplex (verts (n + 1))
            (affineIndependent_verts (n + 1))).space.Nonempty :=
          ⟨ψ fun _ ↦ 1, hψ.bijOn.mapsTo ⟨fun _ ↦ by simp, 0, by simp⟩⟩
        have hxa : x = a := by
          have hmin : ∀ j, x i ≤ x j := fun j ↦ hi j (Finset.mem_univ j)
          have hxi : x i = d⁻¹ := by rw [← one_div, eq_div_iff hd.ne']; linarith
          funext j
          have h0 : ∀ k ∈ Finset.univ, 0 ≤ x k - a k := fun k _ ↦ by
            have := hmin k; simp only [a]; linarith
          have hs0 : ∑ k, (x k - a k) = 0 := by rw [Finset.sum_sub_distrib, hx1, hsum, sub_self]
          linarith [(Finset.sum_eq_zero_iff_of_nonneg h0).1 hs0 j (Finset.mem_univ j)]
        exact ⟨(y, 0), ⟨hy, by simp⟩, by simp [hxa]⟩
      · set s := 1 - d * x i
        have hs : 0 < s := sub_pos.2 hlt
        refine ⟨(a + s⁻¹ • (x - a), s),
          ⟨mem_space_properFaceComplex_verts.2 ⟨mem_convexHull_verts.2 ⟨fun j ↦ ?_, ?_⟩, i, ?_⟩,
            ⟨hs.le, by simp only [s]; nlinarith [hnn i]⟩⟩, ?_⟩
        · have := hi j (Finset.mem_univ j)
          simp only [a, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          have hpos : 0 ≤ s * d⁻¹ + (x j - d⁻¹) := by
            simp only [s]
            field_simp
            nlinarith
          calc (0 : ℝ) ≤ s⁻¹ * (s * d⁻¹ + (x j - d⁻¹)) := mul_nonneg (inv_nonneg.2 hs.le) hpos
            _ = _ := by rw [mul_add, inv_mul_cancel_left₀ hs.ne']
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, hx1]
          ring
        · simp only [a, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          simp only [s] at hs ⊢
          field_simp
          ring
        · simp [smul_smul, hs.ne']
    · rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
      exact (convex_convexHull ℝ _).add_smul_sub_mem haS (space_properFaceComplex_subset hy) hs
  rw [hcone]
  refine isPLCell_coneOver hψ a fun y hy z hz s hs t ht he ↦ ?_
  obtain ⟨hy', i, hi⟩ := mem_space_properFaceComplex_verts.1 hy
  obtain ⟨hz', j, hj⟩ := mem_space_properFaceComplex_verts.1 hz
  have h1 := congrFun he i
  have h2 := congrFun he j
  simp only [a, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hi, hj] at h1 h2
  have hzi := mul_nonneg ht.1.le ((mem_convexHull_verts.1 hz').1 i)
  have hyj := mul_nonneg hs.1.le ((mem_convexHull_verts.1 hy').1 j)
  have hdi : 0 < d⁻¹ := inv_pos.2 hd
  have hst : s = t := by
    have h3 : (t - s) * d⁻¹ = t * z i := by linarith
    have h4 : (s - t) * d⁻¹ = s * y j := by linarith
    rcases lt_trichotomy s t with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  subst hst
  have := smul_right_injective _ hs.1.ne' (add_left_cancel he)
  exact ⟨sub_left_injective this, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {n : ℕ} {B R : Set E} {L : SimplicialComplex ℝ E}

/-- A complex whose space is a cell is a combinatorial manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_of_isPLCell (h : IsPLCell n L.space R)
    (hL : L.faces.Finite) : L.IsCombinatorialManifoldWithBoundary (n + 1) := by
  classical
  obtain ⟨j, p, hj, hp, -⟩ := h.exists_chart
  obtain ⟨i, hi, -⟩ := isPLCell_faceComplex n
  exact isCombinatorialManifoldWithBoundary_of_bijOn
    (isCombinatorialManifoldWithBoundary_sphere_or_ball finite_faceComplex
      (.inr (isCombinatorialBall_faceComplex _ (card_verts (n + 1)))))
    hL (hi.comp hp)

/-- The boundary of the simplex consists of its proper faces. -/
theorem boundary_faceComplex (n : ℕ) :
    (faceComplex (verts (n + 1)) (affineIndependent_verts (n + 1))).boundary (n + 1) =
      properFaceComplex (verts (n + 1)) (affineIndependent_verts (n + 1)) := by
  classical
  refine SimplicialComplex.ext (Set.ext fun t ↦ ?_)
  have hc := card_verts (n + 1)
  constructor
  · rintro ⟨⟨hne, hts⟩, u, hu, htu, huc, -⟩
    refine ⟨hne, hts, fun e ↦ ?_⟩
    have := Finset.card_le_card (e ▸ htu)
    omega
  · rintro ⟨hne, hts, hne'⟩
    obtain ⟨v, hv, hvt⟩ := Finset.exists_of_ssubset ⟨hts, fun h ↦ hne' (hts.antisymm h)⟩
    have htu : t ⊆ (verts (n + 1)).erase v := fun w hw ↦
      Finset.mem_erase.2 ⟨ne_of_mem_of_not_mem hw hvt, hts hw⟩
    refine ⟨⟨hne, hts⟩, _, ⟨hne.mono htu, Finset.erase_subset _ _⟩, htu,
      by rw [Finset.card_erase_of_mem hv]; omega, verts (n + 1),
      ⟨⟨⟨v, hv⟩, subset_rfl⟩, Finset.erase_subset _ _, hc⟩, fun w hw ↦ ?_⟩
    exact Finset.eq_of_subset_of_card_le hw.1.2 (by rw [hw.2.2, hc])

/-- A combinatorial ball is a cell bounded by its boundary complex. -/
theorem isPLCell_of_isCombinatorialBall (hL : L.faces.Finite)
    (h : L.IsCombinatorialBall (n + 1)) : IsPLCell n L.space (L.boundary (n + 1)).space := by
  classical
  obtain ⟨f, hf⟩ := (isCombinatorialBall_iff hL).1 h
  obtain ⟨g, hg, -⟩ := exists_symm_space hL hf
  have := image_space_boundary
    (isCombinatorialManifoldWithBoundary_sphere_or_ball finite_faceComplex
      (.inr (isCombinatorialBall_faceComplex _ (card_verts (n + 1)))))
    (isCombinatorialManifoldWithBoundary_sphere_or_ball hL (.inr h)) hg
  rw [boundary_faceComplex] at this
  obtain ⟨j, hj, hjR⟩ := (isPLCell_faceComplex n).image hg
  exact ⟨j, hj, hjR.trans this⟩

end Canon.ShadowRow

end

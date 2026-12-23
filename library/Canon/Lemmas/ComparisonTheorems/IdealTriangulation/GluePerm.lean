/-
The gluing maps of an ideal triangulation in barycentric coordinates.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Barycentric
import Canon.TuraevViro.IdealTriangulation.Euclidean

/-!
# The gluing maps of an ideal triangulation

The hexagonal faces of an ideal triangulation are glued by affine homeomorphisms that match the
vertices of the tetrahedra.  In barycentric coordinates such a homeomorphism is a permutation of the
four coordinates.

## Main results

* `ComparisonTheorems.IdealTriangulation.exists_perm_coord_glue`: the permutation.
-/

open Set Topology

namespace ComparisonTheorems.IdealTriangulation

/-- An affine function in barycentric coordinates. -/
theorem affineMap_apply_eq_sum (v : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    f x = ∑ b, v.coord b x * f (v b) := by
  conv_lhs => rw [← v.affineCombination_coord_eq_self x]
  rw [Finset.map_affineCombination _ _ _ (v.sum_coord_apply_eq_one x),
    Finset.affineCombination_eq_linear_combination _ _ _ (v.sum_coord_apply_eq_one x)]
  simp

section Hexagon

variable {v : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))} {P : Set (EuclideanSpace ℝ (Fin 3))}

/-- Every hexagonal face of a truncated tetrahedron has a point in its interior. -/
theorem IsTruncatedTetrahedron.exists_interior_face (h : IsTruncatedTetrahedron v P) (a : Fin 4) :
    ∃ x, v.coord a x = 0 ∧ (∀ b ≠ a, 0 < v.coord b x) ∧
      ∀ᶠ y in 𝓝 x, v.coord a y = 0 → y ∈ P := by
  obtain ⟨cut, hneg, hdisj, rfl⟩ := h
  have hpos : ∀ b c, b ≠ c → 0 < cut b (v c) := fun b c hbc =>
    hdisj c b hbc.symm _ (subset_convexHull ℝ _ (mem_range_self c)) (hneg c).le
  -- the corner on the edge from `b` to `c` that is nearer to `b`
  have hcorner : ∀ b c, b ≠ c → ∃ y, 0 < v.coord b y ∧ 0 < v.coord c y ∧
      (∀ d, d ≠ b → d ≠ c → v.coord d y = 0) ∧ cut b y = 0 ∧ ∀ d ≠ b, 0 < cut d y := by
    intro b c hbc
    have h1 := hneg b
    have h2 := hpos b c hbc
    have h3 : cut b (v c) - cut b (v b) ≠ 0 := by linarith
    set t := -cut b (v b) / (cut b (v c) - cut b (v b))
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hy (f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ) :
        f (AffineMap.lineMap (v b) (v c) t) = t * (f (v c) - f (v b)) + f (v b) := by
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
    have hb : 0 < v.coord b (AffineMap.lineMap (v b) (v c) t) := by
      rw [hy, v.coord_apply_eq, v.coord_apply_ne hbc]
      linarith
    have hc : 0 < v.coord c (AffineMap.lineMap (v b) (v c) t) := by
      rw [hy, v.coord_apply_eq, v.coord_apply_ne hbc.symm]
      linarith
    have hd : ∀ d, d ≠ b → d ≠ c → v.coord d (AffineMap.lineMap (v b) (v c) t) = 0 :=
      fun d hdb hdc => by rw [hy, v.coord_apply_ne hdb, v.coord_apply_ne hdc]; ring
    have h0 : cut b (AffineMap.lineMap (v b) (v c) t) = 0 := by
      rw [hy, div_mul_cancel₀ _ h3]
      ring
    refine ⟨_, hb, hc, hd, h0, fun d hdb => hdisj b d hdb.symm _ (mem_convexHull_iff.2 fun e => ?_)
      h0.le⟩
    rcases eq_or_ne e b with rfl | heb
    · exact hb.le
    rcases eq_or_ne e c with rfl | hec
    · exact hc.le
    exact (hd e heb hec).ge
  have habc : ∀ a : Fin 4, ∃ b c d, b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ b ≠ c ∧ c ≠ d ∧ d ≠ b ∧
      ∀ e, e = a ∨ e = b ∨ e = c ∨ e = d := by decide
  obtain ⟨b, c, d, hba, hca, hda, hbc, hcd, hdb, he⟩ := habc a
  obtain ⟨y₁, h1b, h1c, h1, h1', h1''⟩ := hcorner b c hbc
  obtain ⟨y₂, h2c, h2d, h2, h2', h2''⟩ := hcorner c d hcd
  obtain ⟨y₃, h3d, h3b, h3, h3', h3''⟩ := hcorner d b hdb
  have hy (f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ) :
      f (midpoint ℝ y₁ (midpoint ℝ y₂ y₃)) = f y₁ / 2 + f y₂ / 4 + f y₃ / 4 := by
    rw [f.map_midpoint, f.map_midpoint, midpoint_eq_smul_add, midpoint_eq_smul_add]
    simp only [smul_eq_mul, invOf_eq_inv]
    ring
  have hpos' : ∀ e ≠ a, 0 < v.coord e (midpoint ℝ y₁ (midpoint ℝ y₂ y₃)) := by
    intro e hea
    rw [hy]
    rcases he e with rfl | rfl | rfl | rfl
    · exact absurd rfl hea
    · rw [h2 _ hbc hdb.symm]
      linarith
    · rw [h3 _ hcd hbc.symm]
      linarith
    · rw [h1 _ hdb hcd.symm]
      linarith
  have hcut : ∀ e, 0 < cut e (midpoint ℝ y₁ (midpoint ℝ y₂ y₃)) := by
    intro e
    rw [hy]
    rcases he e with rfl | rfl | rfl | rfl
    · linarith [h1'' e hba.symm, h2'' e hca.symm, h3'' e hda.symm]
    · linarith [h2'' e hbc, h3'' e hdb.symm]
    · linarith [h1'' e hbc.symm, h3'' e hcd]
    · linarith [h1'' e hdb, h2'' e hcd.symm]
  refine ⟨midpoint ℝ y₁ (midpoint ℝ y₂ y₃), ?_, hpos', ?_⟩
  · rw [hy, h1 a hba.symm hca.symm, h2 a hca.symm hda.symm, h3 a hda.symm hba.symm]
    norm_num
  · have h5 : ∀ᶠ y in 𝓝 (midpoint ℝ y₁ (midpoint ℝ y₂ y₃)), ∀ e, 0 < cut e y :=
      Filter.eventually_all.2 fun e =>
        (cut e).continuous_of_finiteDimensional.continuousAt.eventually (lt_mem_nhds (hcut e))
    have h6 : ∀ᶠ y in 𝓝 (midpoint ℝ y₁ (midpoint ℝ y₂ y₃)), ∀ e, e ≠ a → 0 < v.coord e y :=
      Filter.eventually_all.2 fun e => by
        by_cases hea : e = a
        · exact Filter.Eventually.of_forall fun y h => absurd hea h
        · exact ((v.coord e).continuous_of_finiteDimensional.continuousAt.eventually
            (lt_mem_nhds (hpos' e hea))).mono fun y h _ => h
    filter_upwards [h5, h6] with y h7 h8 h9
    refine ⟨mem_convexHull_iff.2 fun e => ?_, fun e => (h7 e).le⟩
    rcases eq_or_ne e a with rfl | hea
    · exact h9.ge
    · exact (h8 e hea).le

end Hexagon

variable {M : Type*} [TopologicalSpace M] (S : IdealTriangulation M)

/-- **The gluing maps in barycentric coordinates.**  The homeomorphism that glues two hexagonal
faces of an ideal triangulation permutes the barycentric coordinates. -/
theorem exists_perm_coord_glue (i : S.Pair) :
    ∃ σ : Equiv.Perm (Fin 4), σ (S.first i).2 = (S.second i).2 ∧
      ∀ (x : hexagon S.vertex S.piece (S.first i)) (b : Fin 4),
        (S.vertex (S.second i).1).coord (σ b) (S.glue i x) =
          (S.vertex (S.first i).1).coord b x := by
  classical
  obtain ⟨A, hA, hv⟩ := S.isAffine_glue i
  obtain ⟨x₀, h0, hpos, hnhds⟩ :=
    (S.isTruncatedTetrahedron (S.first i).1).exists_interior_face (S.first i).2
  set v := S.vertex (S.first i).1
  set w := S.vertex (S.second i).1
  set a := (S.first i).2
  set a' := (S.second i).2
  choose! g hg using hv
  -- the images of the vertices, with `a` sent to `a'`
  let g' : Fin 4 → Fin 4 := Function.update g a a'
  have hg' : ∀ b ≠ a, g' b = g b := fun b hb => Function.update_of_ne hb _ _
  have hsum (x : EuclideanSpace ℝ (Fin 3)) (hx : v.coord a x = 0) (c : Fin 4) :
      w.coord c (A x) = ∑ b, if c = g' b then v.coord b x else 0 := by
    rw [← AffineMap.comp_apply, affineMap_apply_eq_sum v]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hba : b = a
    · rw [hba, hx, zero_mul, ite_self]
    · rw [AffineMap.comp_apply, hg b hba, w.coord_apply, hg' b hba, mul_ite, mul_one, mul_zero]
  have hmem₀ : x₀ ∈ hexagon S.vertex S.piece (S.first i) := ⟨hnhds.self_of_nhds h0, h0⟩
  have hinj : Function.Injective g' := by
    have ha : ∀ b ≠ a, g' b ≠ a' := fun b hb h => by
      have h1 : w.coord a' (A x₀) = 0 := hA ⟨x₀, hmem₀⟩ ▸ (S.glue i ⟨x₀, hmem₀⟩).2.2
      rw [hsum x₀ h0, Finset.sum_eq_zero_iff_of_nonneg] at h1
      · have h2 := h1 b (Finset.mem_univ b)
        rw [if_pos h.symm] at h2
        exact (hpos b hb).ne' h2
      · intro c _
        split_ifs
        · rcases eq_or_ne c a with rfl | hc
          exacts [h0.ge, (hpos c hc).le]
        · exact le_rfl
    intro b c hbc
    rcases eq_or_ne b a with rfl | hb
    · by_contra hc
      exact ha c (Ne.symm hc) (hbc.symm.trans (Function.update_self _ _ _))
    rcases eq_or_ne c a with rfl | hc
    · exact absurd (hbc.trans (Function.update_self _ _ _)) (ha b hb)
    have hlin : A.linear (v b - v c) = 0 := by
      rw [← vsub_eq_sub, A.linearMap_vsub, hg b hb, hg c hc, ← hg' b hb, ← hg' c hc, hbc, vsub_self]
    have hcoord (ε : ℝ) : v.coord a (ε • (v b - v c) + x₀) = 0 := by
      rw [← vadd_eq_add, AffineMap.map_vadd, map_smul, ← vsub_eq_sub (v b),
        AffineMap.linearMap_vsub, v.coord_apply_ne hb.symm, v.coord_apply_ne hc.symm, h0]
      simp
    have hlim : Filter.Tendsto (fun ε : ℝ => ε • (v b - v c) + x₀) (𝓝 0) (𝓝 x₀) := by
      have : Continuous fun ε : ℝ => ε • (v b - v c) + x₀ := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨ε, hε, hε0⟩ := (((hlim.eventually hnhds).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
    have hAε : A (ε • (v b - v c) + x₀) = A x₀ := by
      rw [← vadd_eq_add, A.map_vadd, map_smul, hlin, smul_zero, zero_vadd]
    have h1 : S.glue i ⟨_, hε (hcoord ε), hcoord ε⟩ = S.glue i ⟨x₀, hmem₀⟩ :=
      Subtype.ext ((hA _).trans (hAε.trans (hA ⟨x₀, hmem₀⟩).symm))
    have h2 := congrArg Subtype.val ((S.glue i).injective h1)
    exact v.ind.injective (sub_eq_zero.1 ((smul_eq_zero.1 (add_eq_right.1 h2)).resolve_left hε0))
  refine ⟨Equiv.ofBijective g' (Finite.injective_iff_bijective.1 hinj), Function.update_self _ _ _,
    fun x b => ?_⟩
  rw [hA, hsum x x.2.2]
  simp [hinj.eq_iff]

end ComparisonTheorems.IdealTriangulation

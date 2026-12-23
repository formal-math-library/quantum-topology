/-
Standard spheres glued along a common disc.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.FacetSplit
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.SimplexMove
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex

/-!
# Standard spheres glued along a disc

Two standard spheres with a common straightened disc that otherwise share nothing make a standard
sphere of the two other discs, at polynomial cost: one sphere bounds a ball that the other disc
avoids, this ball goes to a tetrahedron with the common disc on one facet, and one move across the
tetrahedron carries that disc onto the rest of the sphere.

## Main results

* `LowDimensionalTopology.Tower.isStandardSphere_union`.

This file contains auxiliary lemmas only.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A compact set with frontier in a convex set lies in it. -/
theorem subset_of_frontier_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {K C : Set E} (hK : IsCompact K) (hC : Convex ℝ C) (h : frontier K ⊆ C) :
    K ⊆ C := by
  intro x hx
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  -- in either direction the last point of the set is on the frontier
  have key : ∀ u : E, u ≠ 0 → ∃ t : ℝ, 0 ≤ t ∧ x + t • u ∈ C := fun u hu => by
    set I : Set ℝ := {t | 0 ≤ t ∧ x + t • u ∈ K}
    have hI : IsClosed I := isClosed_Ici.inter (hK.isClosed.preimage (by fun_prop))
    have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, by simpa using hx⟩
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    have hbdd : BddAbove I := ⟨(M + ‖x‖) / ‖u‖, fun t ⟨ht, htK⟩ => by
      rw [le_div_iff₀ (norm_pos_iff.2 hu)]
      calc t * ‖u‖ = ‖x + t • u - x‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        _ ≤ ‖x + t • u‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ M + ‖x‖ := add_le_add (hM _ htK) le_rfl⟩
    obtain ⟨ht, htK⟩ := hI.csSup_mem ⟨0, h0⟩ hbdd
    set t₀ := sSup I
    refine ⟨t₀, ht, h ⟨subset_closure htK, fun hint => ?_⟩⟩
    have hev : ∀ᶠ t : ℝ in nhds t₀, x + t • u ∈ interior K :=
      (show Continuous fun t : ℝ => x + t • u by fun_prop).continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds hint)
    obtain ⟨t, htint, htlt⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi t₀))).exists
    exact absurd (le_csSup hbdd ⟨ht.trans (le_of_lt htlt), interior_subset htint⟩) (not_le.2 htlt)
  obtain ⟨s, hs, hsC⟩ := key w hw
  obtain ⟨t, ht, htC⟩ := key (-w) (neg_ne_zero.2 hw)
  rcases (add_nonneg hs ht).eq_or_lt with h0 | hpos
  · obtain rfl : s = 0 := by linarith
    simpa using hsC
  · have hmem := hC hsC htC (div_nonneg ht hpos.le) (div_nonneg hs hpos.le)
      (by rw [← add_div, add_comm t s, div_self hpos.ne'])
    convert hmem using 1
    match_scalars <;> field_simp <;> ring

/-- A homeomorphism carries a disc to a disc. -/
theorem IsDiscWithRim.image {X Z : Set Space3} (h : IsDiscWithRim X Z) (g : Space3 ≃ₜ Space3) :
    IsDiscWithRim (g '' X) (g '' Z) := by
  obtain ⟨j, hj, hji, rfl, rfl⟩ := h
  exact ⟨g ∘ j, g.continuous.comp_continuousOn hj,
    fun x hx y hy e => hji hx hy (g.injective e), image_comp _ _ _, image_comp _ _ _⟩

/-- The other disc avoids one of the balls. -/
theorem exists_free_side {X₁ X₂ A Z : Set Space3} (hd : IsDiscWithRim X₂ Z)
    (h₁₂ : X₁ ∩ X₂ = Z) (hX₁ : X₁ ∩ A = Z) (hX₂ : X₂ ∩ A = Z) (g₁ g₂ : Space3 ≃ₜ Space3)
    (c₁ c₂ : AffineBasis (Fin 4) ℝ Space3)
    (hg₁ : g₁ '' (X₁ ∪ A) = frontier (convexHull ℝ (range c₁)))
    (hg₂ : g₂ '' (X₂ ∪ A) = frontier (convexHull ℝ (range c₂))) :
    X₂ ∩ g₁ ⁻¹' convexHull ℝ (range c₁) = Z ∨ X₁ ∩ g₂ ⁻¹' convexHull ℝ (range c₂) = Z := by
  set C₁ := convexHull ℝ (range c₁)
  set C₂ := convexHull ℝ (range c₂)
  have hc₁ : IsCompact C₁ := (finite_range c₁).isCompact_convexHull ℝ
  have hc₂ : IsCompact C₂ := (finite_range c₂).isCompact_convexHull ℝ
  have hZ₁ : Z ⊆ X₁ := hX₁ ▸ inter_subset_left
  have hbd₁ : ∀ x ∈ X₁ ∪ A, g₁ x ∈ C₁ := fun x hx =>
    hc₁.isClosed.frontier_subset (hg₁ ▸ mem_image_of_mem g₁ hx)
  have hbd₂ : ∀ x ∈ X₂ ∪ A, g₂ x ∈ C₂ := fun x hx =>
    hc₂.isClosed.frontier_subset (hg₂ ▸ mem_image_of_mem g₂ hx)
  have hoff : ∀ x ∈ X₂ \ Z, g₁ x ∈ interior C₁ ∪ C₁ᶜ := fun x hx => by
    by_contra h
    simp only [mem_union, mem_compl_iff, not_or, not_not] at h
    have hfr : g₁ x ∈ frontier C₁ := ⟨subset_closure h.2, h.1⟩
    rw [← hg₁, g₁.injective.mem_set_image] at hfr
    rcases hfr with hx' | hx'
    · exact hx.2 (h₁₂ ▸ ⟨hx', hx.1⟩)
    · exact hx.2 (hX₂ ▸ ⟨hx.1, hx'⟩)
  have hconn := (hd.isConnected_diff.1.image g₁ g₁.continuous.continuousOn).isPreconnected
  rcases hconn.subset_or_subset isOpen_interior hc₁.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (image_subset_iff.2 hoff) with h | h
  swap
  · left
    refine Subset.antisymm (fun x ⟨hx, hxB⟩ => ?_)
      fun x hx => ⟨hd.rim_subset hx, hbd₁ x (.inl (hZ₁ hx))⟩
    by_contra hxZ
    exact h (mem_image_of_mem g₁ ⟨hx, hxZ⟩) hxB
  · -- the second ball lies in the first
    right
    have hsub : g₁ '' (g₂ ⁻¹' C₂) ⊆ C₁ := by
      refine subset_of_frontier_subset ((g₂.isCompact_preimage.2 hc₂).image g₁.continuous)
        (convex_convexHull ℝ _) ?_
      rw [← g₁.image_frontier, ← g₂.preimage_frontier, ← hg₂, g₂.preimage_image]
      rintro _ ⟨x, hx, rfl⟩
      rcases hx with hx | hx
      · by_cases hxZ : x ∈ Z
        · exact hbd₁ x (.inl (hZ₁ hxZ))
        · exact interior_subset (h (mem_image_of_mem g₁ ⟨hx, hxZ⟩))
      · exact hbd₁ x (.inr hx)
    refine Subset.antisymm (fun x ⟨hx, hxB⟩ => ?_)
      fun x hx => ⟨hZ₁ hx, hbd₂ x (.inl (hd.rim_subset hx))⟩
    by_contra hxZ
    have hfr : g₁ x ∈ frontier C₁ := hg₁ ▸ mem_image_of_mem g₁ (.inl hx)
    have hint : x ∈ interior (g₂ ⁻¹' C₂) := by
      by_contra hn
      have hfr₂ : x ∈ frontier (g₂ ⁻¹' C₂) := ⟨subset_closure hxB, hn⟩
      rw [← g₂.preimage_frontier, ← hg₂, g₂.preimage_image] at hfr₂
      rcases hfr₂ with hx' | hx'
      · exact hxZ (h₁₂ ▸ ⟨hx, hx'⟩)
      · exact hxZ (hX₁ ▸ ⟨hx, hx'⟩)
    refine hfr.2 (interior_mono hsub ?_)
    rw [← g₁.image_interior]
    exact mem_image_of_mem g₁ hint

/-- The image of a straightened disc is a union of finitely many polytopes. -/
theorem exists_polytopes {K : ℕ} (c : AffineBasis (Fin 4) ℝ Space3)
    {b : AffineBasis (Fin 3) ℝ ℂ} {Y Z : Set Space3} (hY : IsStraightened K b Y Z) :
    ∃ 𝒳 : Finset (Finset Space3), (⋃ t ∈ 𝒳, convexHull ℝ (t : Set Space3)) = Y := by
  classical
  obtain ⟨-, h, hi, hinv, hbij, -, -, hic, -, hip⟩ := hY
  have himg : hi '' convexHull ℝ (range b) = Y := (hbij.symm hinv.symm).image_eq
  set T : Fin 1 → Fin 4 → Space3 := fun _ => ![c 0, c 1, c 2, c 2]
  set P := ⋃ i, convexHull ℝ (range (T i))
  have hPimg : P = lowerLift c b '' convexHull ℝ (range b) := by
    simp only [P, T, iUnion_const]
    rw [AffineMap.image_convexHull, ← range_comp]
    congr 1
    have hv : ∀ i : Fin 3, lowerLift c b (b i) = c i.castSucc := fun i => by
      fin_cases i <;> simp [lowerLift, Fin.sum_univ_three, b.coord_apply]
    ext x
    simp only [mem_range, Function.comp_apply, hv]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩
      exact ⟨i.castSucc, by fin_cases i <;> rfl⟩
  have hmaps : MapsTo (facetProjection c b) P (convexHull ℝ (range b)) := by
    rw [hPimg]
    rintro _ ⟨y, hy, rfl⟩
    rwa [facetProjection_lowerLift]
  obtain ⟨S, -, hS, -, hun, -⟩ := IsPolyhedronWith.exists_complex_affine (t := 1)
    (f := hi ∘ facetProjection c b) ⟨1, le_rfl, T, rfl⟩
    (hip.comp (hasPiecesOn_affine (facetProjection c b) P) hmaps)
    (hic.comp (facetProjection c b).continuous_of_finiteDimensional.continuousOn hmaps)
  choose! A hA using fun s (hs : s ∈ S) => (hS s hs).2.2.2.2
  refine ⟨S.image fun s => s.image (A s), ?_⟩
  rw [Finset.set_biUnion_finset_image]
  have hpiece : ∀ s ∈ S, convexHull ℝ ((s.image (A s) : Finset Space3) : Set Space3) =
      (hi ∘ facetProjection c b) '' convexHull ℝ (s : Set Space3) := fun s hs => by
    rw [Finset.coe_image, ← AffineMap.image_convexHull]
    exact image_congr fun x hx => (hA s hs hx).symm
  rw [iUnion₂_congr hpiece, ← image_iUnion₂, ← hun,
    show (⋃ i, convexHull ℝ (range (T i))) = _ from hPimg, image_image]
  simp only [Function.comp_apply, facetProjection_lowerLift]
  exact himg

/-- The number of pieces of the glueing map is polynomial. -/
theorem gluePieces_le {K₁ K₂ KA : ℕ} :
    K₂ * (20 * (K₁ * KA + 3 * (84 * (2 * (84 * (K₁ * KA * 9)) ^ 2 + 2) ^ 2) ^ 4 * (K₁ * KA)) *
      K₁ * (7 * (20 * (K₁ * KA + 3 * (84 * (2 * (84 * (K₁ * KA * 9)) ^ 2 + 2) ^ 2) ^ 4 *
      (K₁ * KA)) * K₁))) ≤ (K₁ + K₂ + KA + 2) ^ 1000 := by
  set n := K₁ + K₂ + KA + 2 with hn
  have hn2 : 2 ≤ n := by omega
  have num : ∀ {a e}, a ≤ 2 ^ e → a ≤ n ^ e := fun h => h.trans (Nat.pow_le_pow_left hn2 _)
  have mul : ∀ {a b d e f}, a ≤ n ^ d → b ≤ n ^ e → d + e ≤ f → a * b ≤ n ^ f := fun ha hb h =>
    (Nat.mul_le_mul ha hb).trans ((pow_add _ _ _).symm.trans_le
      (Nat.pow_le_pow_right (by omega) h))
  have add : ∀ {a b d e f}, a ≤ n ^ d → b ≤ n ^ e → d + 1 ≤ f → e + 1 ≤ f → a + b ≤ n ^ f := by
    intro a b d e f ha hb hd he
    have h1 := Nat.pow_le_pow_right (show 1 ≤ n by omega) (show d ≤ f - 1 by omega)
    have h2 := Nat.pow_le_pow_right (show 1 ≤ n by omega) (show e ≤ f - 1 by omega)
    have h3 : 2 * n ^ (f - 1) ≤ n ^ f := by
      conv_rhs => rw [show f = (f - 1) + 1 by omega, pow_succ']
      exact Nat.mul_le_mul_right _ hn2
    omega
  have pw : ∀ {a d} e {f}, a ≤ n ^ d → d * e ≤ f → a ^ e ≤ n ^ f := fun {a d} e {f} ha h =>
    (Nat.pow_le_pow_left ha e).trans ((pow_mul _ _ _).symm.trans_le
      (Nat.pow_le_pow_right (by omega) h))
  have h1 : K₁ ≤ n ^ 1 := by rw [pow_one]; omega
  have h2 : K₂ ≤ n ^ 1 := by rw [pow_one]; omega
  have hA : KA ≤ n ^ 1 := by rw [pow_one]; omega
  have hK : K₁ * KA ≤ n ^ 2 := mul h1 hA le_rfl
  have e1 : 84 * (K₁ * KA * 9) ≤ n ^ 13 :=
    mul (num (e := 7) (by norm_num)) (mul hK (num (e := 4) (by norm_num)) le_rfl) (by norm_num)
  have e2 : 2 * (84 * (K₁ * KA * 9)) ^ 2 + 2 ≤ n ^ 28 :=
    add (mul (num (e := 1) (by norm_num)) (pw 2 e1 le_rfl) le_rfl) (num (e := 1) (by norm_num))
      (by norm_num) (by norm_num)
  have e3 : 20 * (K₁ * KA + 3 * (84 * (2 * (84 * (K₁ * KA * 9)) ^ 2 + 2) ^ 2) ^ 4 * (K₁ * KA))
      ≤ n ^ 262 :=
    mul (num (e := 5) (by norm_num)) (add hK (mul (mul (num (e := 2) (by norm_num))
      (pw 4 (mul (num (e := 7) (by norm_num)) (pw 2 e2 le_rfl) le_rfl) le_rfl) le_rfl) hK le_rfl)
      (by norm_num) le_rfl) (by norm_num)
  have e4 := mul e3 h1 (le_refl (262 + 1))
  exact mul h2 (mul e4 (mul (num (e := 3) (by norm_num)) e4 le_rfl) le_rfl) (by norm_num)

/-- **The glueing when the second disc avoids the first ball.** -/
theorem isStandardSphere_union_of_free {K₁ K₂ KA : ℕ} {X₁ X₂ A Z : Set Space3}
    {b : AffineBasis (Fin 3) ℝ ℂ} (hA : IsStraightened KA b A Z) (h₁ : IsDiscWithRim X₁ Z)
    (h₂ : IsDiscWithRim X₂ Z) (hX₁ : X₁ ∩ A = Z) (hX₂ : X₂ ∩ A = Z) {g₁ g₂ : Space3 ≃ₜ Space3}
    {c₁ c₂ : AffineBasis (Fin 4) ℝ Space3} (hg₁p : HasPieces K₁ g₁) (hg₂p : HasPieces K₂ g₂)
    (hg₂b : Bornology.IsBounded {x | g₂ x ≠ x})
    (hg₁ : g₁ '' (X₁ ∪ A) = frontier (convexHull ℝ (range c₁)))
    (hg₂ : g₂ '' (X₂ ∪ A) = frontier (convexHull ℝ (range c₂)))
    (hfree : X₂ ∩ g₁ ⁻¹' convexHull ℝ (range c₁) = Z) :
    IsStandardSphere ((K₁ + K₂ + KA + 2) ^ 1000) (X₁ ∪ X₂) := by
  classical
  have hKA : 1 ≤ KA := by
    obtain ⟨-, -, hi, -, -, -, -, -, -, hip⟩ := hA
    obtain ⟨P, hP⟩ := hip
    obtain ⟨i, -⟩ := hP _ (subset_convexHull ℝ _ (mem_range_self 0))
    exact (Nat.zero_le _).trans_lt i.isLt
  have hK₁ : 1 ≤ K₁ := by
    obtain ⟨P, hP⟩ := hg₁p
    obtain ⟨i, -⟩ := hP 0 (mem_univ _)
    exact (Nat.zero_le _).trans_lt i.isLt
  -- the common disc onto a facet
  obtain ⟨G, hG, hGA, hGX, hGC⟩ := exists_facetSplit (Nat.mul_pos hK₁ hKA) c₁
    (hA.image g₁ hg₁p) (h₁.image g₁) (by rw [← image_inter g₁.injective, hX₁])
    (by rw [← image_union, hg₁])
  set N := 20 * (K₁ * KA + 3 * (84 * (2 * (84 * (K₁ * KA * 9)) ^ 2 + 2) ^ 2) ^ 4 * (K₁ * KA))
  let K : Space3 ≃ₜ Space3 := g₁.trans G
  have hK : HasPieces (N * K₁) K := hG.comp hg₁p
  have hKA' : K '' A = facetUnion c₁ {3} := by rw [← hGA, ← image_comp]; rfl
  have hKX : K '' X₁ = facetUnion c₁ {3}ᶜ := by rw [← hGX, ← image_comp]; rfl
  -- the second disc as polytopes
  have hX₂s := ((exists_isStraightened_complement c₂ (hA.image g₂ hg₂p) (h₂.image g₂)
    (by rw [← image_inter g₂.injective, hX₂]) (by rw [← image_union, hg₂])).image g₂.symm
      hg₂p.symm).image K hK
  have hback : g₂.symm '' (g₂ '' X₂) = X₂ := g₂.toEquiv.symm_image_image X₂
  rw [hback] at hX₂s
  obtain ⟨𝒳, h𝒳⟩ := exists_polytopes c₁ hX₂s
  obtain ⟨s, hsp, hsb, hsfix, hsimg⟩ := exists_simplexMove c₁ (Q := {3}) (P := {3}ᶜ) (by simp)
    ⟨0, by simp⟩ rfl 𝒳 fun t ht x hx hn => by
      have hxX : x ∈ K '' X₂ := h𝒳 ▸ mem_biUnion ht hx
      obtain ⟨y, hy, rfl⟩ := hxX
      have hyC : g₁ y ∈ convexHull ℝ (range c₁) := by
        have : K y ∈ G '' convexHull ℝ (range c₁) := by
          rw [hGC, c₁.convexHull_eq_nonneg_coord]
          exact hn
        exact G.injective.mem_set_image.1 this
      have hyZ : y ∈ Z := hfree ▸ ⟨hy, hyC⟩
      exact ⟨(hKA' ▸ mem_image_of_mem K (hA.1 hyZ) : K y ∈ facetUnion c₁ {3}).2,
        (hKX ▸ mem_image_of_mem K (h₁.rim_subset hyZ) : K y ∈ facetUnion c₁ {3}ᶜ).2⟩
  let M : Space3 ≃ₜ Space3 := (K.trans s).trans K.symm
  have hM : HasPieces (N * K₁ * (7 * (N * K₁))) M :=
    hK.symm.comp ((hsp.comp hK).mono (Nat.mul_le_mul_right _ (by
      simp [Finset.card_compl])))
  have hMfix : ∀ x ∈ X₂, M x = x := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (h𝒳.symm ▸ mem_image_of_mem K hx)
    show K.symm (s (K x)) = x
    rw [hsfix t ht hxt, id, K.symm_apply_apply]
  have hMA : M '' A = X₁ := by
    have e : M '' A = K.symm '' (s '' (K '' A)) := by
      rw [← image_comp, ← image_comp]; rfl
    rw [e, hKA', show s '' facetUnion c₁ {3} = facetUnion c₁ {3}ᶜ from hsimg, ← hKX]
    exact K.toEquiv.symm_image_image X₁
  refine ⟨M.symm.trans g₂, c₂, ((hg₂p.comp hM.symm).mono gluePieces_le), ?_, ?_⟩
  · have hcpt := (hsb.isCompact_closure.image K.symm.continuous).isBounded
    refine (hcpt.union hg₂b).subset fun x hx => ?_
    by_cases hMx : M.symm x = x
    · exact .inr fun h => hx (by show g₂ (M.symm x) = x; rw [hMx, h])
    · refine .inl ⟨K x, subset_closure fun h => hMx ?_, K.symm_apply_apply x⟩
      rw [M.symm_apply_eq]
      show x = K.symm (s (K x))
      rw [h, K.symm_apply_apply]
  · have e1 : M.symm '' X₁ = A := by rw [← hMA]; exact M.toEquiv.symm_image_image A
    have e2 : M.symm '' X₂ = X₂ := by
      refine (image_congr fun x hx => ?_).trans (image_id X₂)
      rw [id, M.symm_apply_eq, hMfix x hx]
    show (g₂ ∘ M.symm) '' (X₁ ∪ X₂) = _
    rw [image_comp, image_union, e1, e2, union_comm, hg₂]

/-- **Standard spheres with a common disc glue to a standard sphere.** -/
theorem isStandardSphere_union {K₁ K₂ KA : ℕ} {X₁ X₂ A Z : Set Space3}
    {b : AffineBasis (Fin 3) ℝ ℂ} (hA : IsStraightened KA b A Z)
    (h₁ : IsDiscWithRim X₁ Z) (h₂ : IsDiscWithRim X₂ Z) (h₁₂ : X₁ ∩ X₂ = Z)
    (hX₁ : X₁ ∩ A = Z) (hX₂ : X₂ ∩ A = Z)
    (hS₁ : IsStandardSphere K₁ (X₁ ∪ A)) (hS₂ : IsStandardSphere K₂ (X₂ ∪ A)) :
    IsStandardSphere ((K₁ + K₂ + KA + 2) ^ 1000) (X₁ ∪ X₂) := by
  obtain ⟨g₁, c₁, hg₁p, hg₁b, hg₁⟩ := hS₁
  obtain ⟨g₂, c₂, hg₂p, hg₂b, hg₂⟩ := hS₂
  rcases exists_free_side h₂ h₁₂ hX₁ hX₂ g₁ g₂ c₁ c₂ hg₁ hg₂ with h | h
  · exact isStandardSphere_union_of_free hA h₁ h₂ hX₁ hX₂ hg₁p hg₂p hg₂b hg₁ hg₂ h
  · rw [union_comm, show K₁ + K₂ = K₂ + K₁ from add_comm _ _]
    exact isStandardSphere_union_of_free hA h₂ h₁ hX₂ hX₁ hg₂p hg₁p hg₁b hg₂ hg₁ h

end LowDimensionalTopology.Tower

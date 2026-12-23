/-
The cells of the list of a cut in the sides of a target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetSides
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.WalkClasses
import Canon.Lemmas.LowDimensionalTopology.Tower.FaceCorners
import Canon.Lemmas.LowDimensionalTopology.Tower.SegmentWalks
import Canon.Lemmas.NormalSurfaces.Conjugacy.EdgeImage

/-!
# The cells of a cut in the sides of a target

Every member of the list of the cut lies in a convex side of one tetrahedron of the target, on
which the cells of the list are cut out by boundedly many affine functions, and every label of the
cut has a label of the target near it, on its side.

## Main results

* `LowDimensionalTopology.Tower.IsTargetCut.exists_cells`: the cells of the list of the cut in a side.
* `LowDimensionalTopology.Tower.IsTargetCut.exists_near`: the near labels.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Conjugacy (faceSet mem_faceSet convex_faceSet faceSet_subset
  mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The first vertex of a second walk may be left out. -/
theorem MovesWithin.join {α : Type*} {F : α → α → α → Prop} {u v : List α} {p : α}
    (hu : u.getLast? = some p) (hv : v.head? = some p) :
    MovesWithin F 1 (u ++ v) (u ++ v.tail) := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hv
  exact (MovesWithin.repeat_join hu t).symm

section Segments

variable {ι V E : Type*} [AddCommGroup E] [Module ℝ E] {φ : ι → E →ᵃ[ℝ] ℝ} {ν : E → V}
  {F : V → V → V → Prop} {C : Set E} {n : ℕ} {x y : E} {w : List V}

/-- The parameters of a chain are between its ends. -/
theorem IsSignChain.mem {γ : ℝ → E} : ∀ {a b : ℝ} {L : List ℝ}, IsSignChain φ γ a b L →
    ∀ c ∈ a :: L, a ≤ c ∧ c ≤ b
  | a, b, [], h, c, hc => by
    obtain rfl : c = a := by simpa using hc
    exact ⟨le_rfl, le_of_eq h⟩
  | a, b, x :: L, h, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨le_rfl, h.1.trans h.2.2.le⟩
    · obtain ⟨h₁, h₂⟩ := IsSignChain.mem h.2.2 c hc
      exact ⟨h.1.trans h₁, h₂⟩

/-- The vertices of a walk come from points of the segment. -/
theorem IsSegmentWalk.exists_eq (h : IsSegmentWalk φ ν n x y w) {v : V} (hv : v ∈ w) :
    ∃ r ∈ Icc (0 : ℝ) 1, ν (AffineMap.lineMap (k := ℝ) x y r) = v := by
  obtain ⟨L, hL, -, rfl⟩ := h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
  exact ⟨r, hL.mem r hr, rfl⟩

end Segments

/-- The weights of a placed point. -/
theorem sum_placeMap {τ : Type} {N : ℕ} (V : τ → Fin 4 → Fin N) (t : τ) (w : Fin 4 → ℝ) :
    ∑ k, placeMap V t w k = ∑ b, w b := by
  have h : ∀ k, placeMap V t w k = ∑ b, if k = V t b then w b else 0 := fun k => by
    simp [placeMap, Pi.single_apply]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

namespace IsTargetCut

variable {s j : ℕ} {dY dZ : ℕ × List (List ℕ)}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ} (hy : IsTargetCut s j dY V y)
  (hY : IsTetrahedronList dY) (hZ : IsTetrahedronList dZ)
  (φ : tetrahedraSpace dZ ≃ₜ ↥(cutComplement V y))
  {L : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ}
  (hφ : ∀ z, (φ z : Fin (dY.1 + 1) → ℝ) = L z)
  (hmem : ∀ l ∈ dZ.2, ∃ t, ∀ v : Fin (dZ.1 + 1), (v : ℕ) ∈ l →
    L (Pi.single v 1) ∈ placeMap V t '' stdSimplex ℝ (Fin 4))

include hφ in
/-- The list carries its space one to one onto what is left. -/
theorem bijOn_cut : BijOn L (tetrahedraSpace dZ) (cutComplement V y) :=
  ⟨fun u hu => hφ ⟨u, hu⟩ ▸ (φ ⟨u, hu⟩).2,
    fun u hu v hv e => congrArg Subtype.val
      (φ.injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) (Subtype.ext (by rw [hφ, hφ]; exact e))),
    fun z hz => ⟨_, (φ.symm ⟨z, hz⟩).2, by rw [← hφ, φ.apply_symm_apply]⟩⟩

/-- A point supported in a tetrahedron is placed. -/
theorem placeMap_eq_self {t : Fin (tetraList dY).length} {z : Fin (dY.1 + 1) → ℝ}
    (hinj : Injective (V t)) (h : ∀ k, k ∉ range (V t) → z k = 0) :
    placeMap V t (fun b => z (V t b)) = z := by
  funext k
  by_cases hk : k ∈ range (V t)
  · obtain ⟨b, rfl⟩ := hk
    simp [placeMap, Pi.single_apply, hinj.eq_iff]
  · rw [h k hk]
    exact placeMap_apply_of_notMem t _ fun b e => hk ⟨b, e⟩

include hy in
/-- A placed point has no weight off its tetrahedron and all of it in all. -/
theorem placed_spec {t : Fin (tetraList dY).length} {z : Fin (dY.1 + 1) → ℝ}
    (h : z ∈ placeMap V t '' stdSimplex ℝ (Fin 4)) :
    (∀ k, k ∉ range (V t) → z k = 0) ∧ (∀ k, 0 ≤ z k) ∧ ∑ k, z k = 1 := by
  obtain ⟨w, hw, rfl⟩ := h
  refine ⟨fun k hk => placeMap_apply_of_notMem t w fun b e => hk ⟨b, e⟩, fun k => ?_,
    (sum_placeMap V t w).trans hw.2⟩
  by_cases hk : k ∈ range (V t)
  · obtain ⟨b, rfl⟩ := hk
    rw [placeMap_apply_label hy.numbers.label_injective]
    exact hw.1 b
  · exact (placeMap_apply_of_notMem t w fun b e => hk ⟨b, e⟩).ge

include hy hmem in
/-- A carrier in the image: no weight where the image has none. -/
theorem apply_eq_zero {u : Fin (dZ.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace dZ) {v : Fin (dZ.1 + 1)}
    (hv : u v ≠ 0) {k : Fin (dY.1 + 1)} (hk : L u k = 0) : L (Pi.single v 1) k = 0 := by
  obtain ⟨l, hl, hsimp, hl0⟩ := mem_tetrahedraSpace.1 hu
  obtain ⟨t, ht⟩ := hmem l hl
  rw [linearMap_eq_sum L, Finset.sum_apply] at hk
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => ?_).1 hk v (Finset.mem_univ v)
  · simpa [hv] using h
  · by_cases hw : (w : ℕ) ∈ l
    · exact mul_nonneg (hsimp.1 w) ((hy.placed_spec (ht w hw)).2.1 k)
    · simp [hl0 w hw]

include hy hY hφ hmem hZ in
/-- Every member of the list is in one side. -/
theorem exists_member_side {l : List ℕ} (hl : l ∈ dZ.2) :
    ∃ t a, ∀ u ∈ faceSet dZ.1 l, L u ∈ cornerSide V y t a := by
  obtain ⟨hlen, -, hle⟩ := hZ l hl
  obtain ⟨t, ht⟩ := hmem l hl
  have hin : ∀ u ∈ faceSet dZ.1 l, L u ∈ placeMap V t '' stdSimplex ℝ (Fin 4) := by
    intro u hu
    classical
    rw [linearMap_eq_sum L, ← Finset.sum_filter_ne_zero]
    have hsum : ∑ v ∈ Finset.univ.filter (fun v => u v • L (Pi.single v 1) ≠ 0), u v = 1 := by
      refine Eq.trans ?_ (mem_faceSet.1 hu).1.2
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_
      by_contra hne
      have hvl : (v : ℕ) ∈ l := not_not.1 fun h => hne ((mem_faceSet.1 hu).2 v h)
      have h0 : L (Pi.single v 1) = 0 := by simpa [hne] using hv
      simpa [h0] using (hy.placed_spec (ht v hvl)).2.2
    refine ((convex_stdSimplex ℝ (Fin 4)).linear_image _).sum_mem
      (fun v _ => (mem_faceSet.1 hu).1.1 v) hsum fun v hv => ht v ?_
    exact not_not.1 fun h => (Finset.mem_filter.1 hv).2 (by simp [(mem_faceSet.1 hu).2 v h])
  have hsub : faceSet dZ.1 l ⊆ tetrahedraSpace dZ := faceSet_subset hl (fun _ h => h)
  obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (l := l) (by omega)
  have hv' : v < dZ.1 + 1 := Nat.lt_succ_of_le (hle v hv).2
  have hu₀ : Pi.single (⟨v, hv'⟩ : Fin (dZ.1 + 1)) (1 : ℝ) ∈ faceSet dZ.1 l :=
    mem_faceSet.2 ⟨single_mem_stdSimplex ℝ _, fun i hi => by
      simp [show i ≠ ⟨v, hv'⟩ from fun e => hi (e ▸ hv)]⟩
  obtain ⟨w, hw, e⟩ := hin _ hu₀
  obtain ⟨a, -, ha⟩ := hy.exists_cornerSide hY hw (e ▸ (bijOn_cut φ hφ).mapsTo (hsub hu₀))
  refine ⟨t, a, fun u hu => hy.mem_cornerSide_of_forall hY (e ▸ ha) (hin u hu) fun r hr => ?_⟩
  rw [AffineMap.lineMap_apply_module, ← map_smul, ← map_smul, ← map_add]
  exact (bijOn_cut φ hφ).mapsTo (hsub (convex_faceSet _ _ hu₀ hu (sub_nonneg.2 hr.2) hr.1
    (sub_add_cancel 1 r)))

include hy hφ hmem hZ in
/-- On a member the map has a linear inverse, onto all that its tetrahedron carries. -/
theorem exists_inverse {l : List ℕ} (hl : l ∈ dZ.2) :
    ∃ (t : Fin (tetraList dY).length) (A : (Fin (dY.1 + 1) → ℝ) →ₗ[ℝ] Fin (dZ.1 + 1) → ℝ),
      (∀ u, (∀ v : Fin (dZ.1 + 1), (v : ℕ) ∉ l → u v = 0) →
        A (L u) = u ∧ (∀ k, k ∉ range (V t) → L u k = 0) ∧ ∑ k, L u k = ∑ v, u v) ∧
      ∀ z, (∀ k, k ∉ range (V t) → z k = 0) →
        ∃ u, (∀ v : Fin (dZ.1 + 1), (v : ℕ) ∉ l → u v = 0) ∧ L u = z := by
  classical
  obtain ⟨hlen, hnd, hle⟩ := hZ l hl
  obtain ⟨t, ht⟩ := hmem l hl
  let g : Fin 4 → Fin (dZ.1 + 1) := fun b =>
    ⟨l[(b : ℕ)]'(by omega), Nat.lt_succ_of_le (hle _ (List.getElem_mem _)).2⟩
  have hg : Injective g := fun b c e => Fin.ext
    ((hnd.getElem_inj_iff).1 (congrArg Fin.val e))
  have hgl : ∀ b, (g b : ℕ) ∈ l := fun b => List.getElem_mem _
  have hgr : ∀ v : Fin (dZ.1 + 1), (v : ℕ) ∈ l → ∃ b, g b = v := fun v hv => by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hv
    exact ⟨⟨i, by omega⟩, Fin.ext e⟩
  set G := placeMap (fun _ : Unit => g) () with hG
  have hGv : ∀ c b, G c (g b) = c b := fun c b => placeMap_apply_label (fun _ => hg) () c b
  have hG0 : ∀ c (v : Fin (dZ.1 + 1)), (v : ℕ) ∉ l → G c v = 0 := fun c v hv =>
    placeMap_apply_of_notMem () c fun b e => hv (e ▸ hgl b)
  have hGu : ∀ u : Fin (dZ.1 + 1) → ℝ, (∀ v : Fin (dZ.1 + 1), (v : ℕ) ∉ l → u v = 0) →
      G (fun b => u (g b)) = u := fun u hu => funext fun v => by
    by_cases hv : (v : ℕ) ∈ l
    · obtain ⟨b, rfl⟩ := hgr v hv
      exact hGv _ b
    · rw [hG0 _ v hv, hu v hv]
  let P := LinearMap.funLeft ℝ ℝ (V t)
  let T := P ∘ₗ L ∘ₗ G
  have hK : ∀ c : Fin 4 → ℝ, L (G c) = ∑ b, c b • L (Pi.single (g b) 1) := fun c => by
    simp [hG, placeMap, map_sum]
  have hspec : ∀ c, (∀ k, k ∉ range (V t) → L (G c) k = 0) ∧ ∑ k, L (G c) k = ∑ b, c b := by
    intro c
    refine ⟨fun k hk => ?_, ?_⟩
    · simp [hK, Finset.sum_apply, (hy.placed_spec (ht _ (hgl _))).1 k hk]
    · simp only [hK, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, (hy.placed_spec (ht _ (hgl _))).2.2]
  have hPlace : ∀ c, placeMap V t (T c) = L (G c) := fun c =>
    placeMap_eq_self (hy.numbers.label_injective t) (hspec c).1
  have hsub : faceSet dZ.1 l ⊆ tetrahedraSpace dZ := faceSet_subset hl (fun _ h => h)
  have hTinj : Injective T := (injective_iff_map_eq_zero T).2 fun c hc => by
    have hz : L (G c) = 0 := by rw [← hPlace, hc, map_zero]
    have hsum : ∑ b, c b = 0 := by rw [← (hspec c).2, hz]; simp
    set ε : ℝ := 1 / (4 * (1 + ∑ b, |c b|)) with hε
    have hS : (0 : ℝ) ≤ ∑ b, |c b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hεpos : 0 < ε := by positivity
    have hface : ∀ d : Fin 4 → ℝ, (∀ b, |d b| ≤ 1 / 4) → ∑ b, d b = 0 →
        G (fun b => 1 / 4 + d b) ∈ faceSet dZ.1 l := by
      refine fun d hd hd0 => mem_faceSet.2 ⟨⟨fun v => ?_, ?_⟩, hG0 _⟩
      · by_cases hv : (v : ℕ) ∈ l
        · obtain ⟨b, rfl⟩ := hgr v hv
          rw [hGv]
          linarith [abs_le.1 (hd b)]
        · rw [hG0 _ v hv]
      · rw [hG, sum_placeMap, Finset.sum_add_distrib, hd0]
        norm_num
    have h₁ : G (fun b => 1 / 4 + ε * c b) ∈ faceSet dZ.1 l := hface _ (fun b => by
      rw [abs_mul, abs_of_pos hεpos, hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := Finset.single_le_sum (f := fun b => |c b|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ b)
      linarith) (by rw [← Finset.mul_sum, hsum, mul_zero])
    have h₂ : G (fun b => 1 / 4 + (0 : Fin 4 → ℝ) b) ∈ faceSet dZ.1 l :=
      hface 0 (fun b => by simp) (by simp)
    have e : (fun b => 1 / 4 + ε * c b) = (fun b => 1 / 4 + (0 : Fin 4 → ℝ) b) + ε • c := by
      funext b; simp
    have heq := (bijOn_cut φ hφ).injOn (hsub h₁) (hsub h₂)
      (by rw [e, map_add, map_smul, map_add, map_smul, hz, smul_zero, add_zero])
    have := placeMap_injective (fun _ : Unit => hg) () heq
    funext b
    have hb := congrFun this b
    simpa [hεpos.ne'] using hb
  obtain ⟨Ti, hTi⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hTinj)
  refine ⟨t, G ∘ₗ Ti ∘ₗ P, fun u hu => ?_, fun z hz => ?_⟩
  · have e := hGu u hu
    refine ⟨?_, e ▸ (hspec _).1, ?_⟩
    · conv_lhs => rw [← e]
      show G ((Ti ∘ₗ T) fun b => u (g b)) = u
      rw [hTi]
      exact e
    · conv_lhs => rw [← e]
      rw [(hspec _).2]
      conv_rhs => rw [← e]
      rw [hG, sum_placeMap]
  · obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hTinj (P z)
    refine ⟨G c, hG0 c, ?_⟩
    rw [← hPlace, hc]
    exact placeMap_eq_self (hy.numbers.label_injective t) hz

include hy hZ hφ hmem in
/-- **The cells of the list in a side.**  Finitely many affine functions and a vertex for every
point, a label of its weights, with the labels of three points of one cell in one member. -/
theorem exists_cells :
    ∃ (θ : Fin (tetraList dZ).length × Fin (dZ.1 + 1) → (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] ℝ)
      (ν : (Fin (dY.1 + 1) → ℝ) → Fin (dZ.1 + 1)),
      (∀ z ∈ cutComplement V y, ∀ u ∈ tetrahedraSpace dZ, L u = z → u (ν z) ≠ 0) ∧
      ∀ t a, ∀ z₁ ∈ cornerSide V y t a, ∀ z₂ ∈ cornerSide V y t a, ∀ z₃ ∈ cornerSide V y t a,
        SameSigns θ z₁ z₂ → SameSigns θ z₂ z₃ → SameSigns θ z₁ z₃ →
          listFace dZ (ν z₁) (ν z₂) (ν z₃) := by
  classical
  have hlist : ∀ e : Fin (tetraList dZ).length, ∃ l ∈ dZ.2,
      sortLabels dZ.1 l = (tetraList dZ)[(e : ℕ)] := fun e =>
    mem_tetraList.1 (List.getElem_mem e.isLt)
  choose lm hlm hlme using hlist
  choose te A hA using fun e => hy.exists_inverse hZ φ hφ hmem (hlm e)
  have hν : ∀ z, ∃ v, z ∈ cutComplement V y → ∃ u ∈ tetrahedraSpace dZ, L u = z ∧ u v ≠ 0 := by
    intro z
    by_cases hz : z ∈ cutComplement V y
    · obtain ⟨u, hu, rfl⟩ := (bijOn_cut φ hφ).surjOn hz
      obtain ⟨l, hl, hs, -⟩ := mem_tetrahedraSpace.1 hu
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.2.trans_ne one_ne_zero)
      exact ⟨v, fun _ => ⟨u, hu, rfl, hv⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose ν hν using hν
  have hν' : ∀ z ∈ cutComplement V y, ∀ u ∈ tetrahedraSpace dZ, L u = z → u (ν z) ≠ 0 := by
    intro z hz u hu e
    obtain ⟨u', hu', e', hne⟩ := hν z hz
    rwa [(bijOn_cut φ hφ).injOn hu hu' (e.trans e'.symm)]
  refine ⟨fun p => ((LinearMap.proj p.2).comp (A p.1)).toAffineMap, ν, hν',
    fun t a z₁ h₁ z₂ h₂ z₃ h₃ s₁₂ s₂₃ s₁₃ => ?_⟩
  have hC := convex_cornerSide V y t a
  set m := (1 / 3 : ℝ) • z₁ + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • z₂ + (1 / 2 : ℝ) • z₃) with hm
  have hmC : m ∈ cornerSide V y t a :=
    hC h₁ (hC h₂ h₃ (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
  obtain ⟨u, hu, hum⟩ := (bijOn_cut φ hφ).surjOn (hy.cornerSide_subset hmC)
  obtain ⟨l, hl, hsimp, hu0⟩ := mem_tetrahedraSpace.1 hu
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 (mem_tetraList.2 ⟨l, hl, rfl⟩)
  set e : Fin (tetraList dZ).length := ⟨i, hi⟩
  have hsame : ∀ v : Fin (dZ.1 + 1), (v : ℕ) ∈ lm e ↔ (v : ℕ) ∈ l := fun v => by
    have := congrArg ((v : ℕ) ∈ ·) ((hlme e).trans hie)
    simpa [mem_sortLabels, Nat.lt_succ_iff.1 v.isLt] using this
  have hu0' : ∀ v : Fin (dZ.1 + 1), (v : ℕ) ∉ lm e → u v = 0 := fun v hv =>
    hu0 v fun h => hv ((hsame v).2 h)
  obtain ⟨hAu, hmr, -⟩ := (hA e).1 u hu0'
  rw [hum] at hAu hmr
  have key : ∀ z ∈ cornerSide V y t a, (∀ k, m k = 0 → z k = 0) →
      ∃ uz, (∀ v : Fin (dZ.1 + 1), (v : ℕ) ∉ lm e → uz v = 0) ∧ L uz = z ∧ A e z = uz ∧
        ∑ v, uz v = 1 := by
    intro z hz hzm
    obtain ⟨uz, hz0, hLz⟩ := (hA e).2 z fun k hk => hzm k (hmr k hk)
    obtain ⟨hAz, -, hsum⟩ := (hA e).1 uz hz0
    rw [hLz] at hAz hsum
    exact ⟨uz, hz0, hLz, hAz, hsum.symm.trans (hy.placed_spec hz.1).2.2⟩
  have hnn : ∀ k, 0 ≤ z₁ k ∧ 0 ≤ z₂ k ∧ 0 ≤ z₃ k := fun k =>
    ⟨(hy.placed_spec h₁.1).2.1 k, (hy.placed_spec h₂.1).2.1 k, (hy.placed_spec h₃.1).2.1 k⟩
  have hmk : ∀ k, m k = (z₁ k + z₂ k + z₃ k) / 3 := fun k => by
    simp [hm]; ring
  obtain ⟨u₁, a₁, b₁, c₁, d₁⟩ := key z₁ h₁ fun k hk => by
    linarith [hmk k ▸ hk, (hnn k).1, (hnn k).2.1, (hnn k).2.2]
  obtain ⟨u₂, a₂, b₂, c₂, d₂⟩ := key z₂ h₂ fun k hk => by
    linarith [hmk k ▸ hk, (hnn k).1, (hnn k).2.1, (hnn k).2.2]
  obtain ⟨u₃, a₃, b₃, c₃, d₃⟩ := key z₃ h₃ fun k hk => by
    linarith [hmk k ▸ hk, (hnn k).1, (hnn k).2.1, (hnn k).2.2]
  have hu' : ∀ v, u v = (u₁ v + u₂ v + u₃ v) / 3 := fun v => by
    rw [← hAu, hm]
    simp [c₁, c₂, c₃]
    ring
  have hpos : ∀ v, 0 ≤ u₁ v ∧ 0 ≤ u₂ v ∧ 0 ≤ u₃ v := fun v => by
    have p₁ : 0 ≤ u₁ v * u₂ v := by simpa [c₁, c₂] using s₁₂ (e, v)
    have p₂ : 0 ≤ u₂ v * u₃ v := by simpa [c₂, c₃] using s₂₃ (e, v)
    have p₃ : 0 ≤ u₁ v * u₃ v := by simpa [c₁, c₃] using s₁₃ (e, v)
    have := hsimp.1 v
    rw [hu' v] at this
    refine ⟨?_, ?_, ?_⟩ <;> by_contra! hneg <;> nlinarith
  have hvert : ∀ z uz, z ∈ cornerSide V y t a →
      (∀ v : Fin (dZ.1 + 1), (v : ℕ) ∉ lm e → uz v = 0) → (∀ v, 0 ≤ uz v) → L uz = z →
      ∑ v, uz v = 1 → (ν z : ℕ) ∈ lm e := by
    intro z uz hz hz0 hz1 hzL hzs
    refine not_not.1 fun hne => hν' z (hy.cornerSide_subset hz) uz ?_ hzL (hz0 _ hne)
    exact faceSet_subset (hlm e) (fun _ h => h) (mem_faceSet.2 ⟨⟨hz1, hzs⟩, hz0⟩)
  exact ⟨lm e, hlm e, hvert z₁ u₁ h₁ a₁ (fun v => (hpos v).1) b₁ d₁,
    hvert z₂ u₂ h₂ a₂ (fun v => (hpos v).2.1) b₂ d₂,
    hvert z₃ u₃ h₃ a₃ (fun v => (hpos v).2.2) b₃ d₃⟩

include hy hY hZ hφ hmem in
/-- Near labels: every label of the cut has a label of the target on its side, and a point of a
side has the one of its vertex on it. -/
theorem exists_near :
    ∃ h : Fin (dZ.1 + 1) → Fin (dY.1 + 1),
      (∀ c : Fin (dZ.1 + 1), (c : ℕ) ∈ dZ.2.flatten → L (Pi.single c 1) (h c) ≠ 0 ∧
        5 / 8 ≤ sideWeight (IsCrossed V y) (h c) (L (Pi.single c 1))) ∧
      ∀ t a, ∀ u ∈ tetrahedraSpace dZ, L u ∈ cornerSide V y t a → ∀ c, u c ≠ 0 →
        L u (h c) ≠ 0 ∧ ∃ b, V t b = h c ∧ ¬IsCrossed V y (V t a) (V t b) := by
  have hex : ∀ c : Fin (dZ.1 + 1), ∃ i, (c : ℕ) ∈ dZ.2.flatten → L (Pi.single c 1) i ≠ 0 ∧
      5 / 8 ≤ sideWeight (IsCrossed V y) i (L (Pi.single c 1)) := by
    intro c
    by_cases hc : (c : ℕ) ∈ dZ.2.flatten
    · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
      have hface : Pi.single c (1 : ℝ) ∈ faceSet dZ.1 l := mem_faceSet.2
        ⟨single_mem_stdSimplex ℝ _, fun i hi => by simp [show i ≠ c from fun e => hi (e ▸ hcl)]⟩
      obtain ⟨t, a, hside⟩ := hy.exists_member_side hY hZ φ hφ hmem hl
      obtain ⟨w, hw, e⟩ := (hside _ hface).1
      obtain ⟨b, hb, hb'⟩ := hy.exists_cornerSide hY hw (e ▸ hy.cornerSide_subset (hside _ hface))
      refine ⟨V t b, fun _ => ⟨?_, e ▸ hb'.2⟩⟩
      rw [← e, placeMap_apply_label hy.numbers.label_injective]
      exact hb
    · exact ⟨0, fun h => absurd h hc⟩
  choose h hh using hex
  refine ⟨h, hh, fun t a u hu hz c hc => ?_⟩
  obtain ⟨l, hl, hs, hl0⟩ := mem_tetrahedraSpace.1 hu
  have hcl : (c : ℕ) ∈ l := not_not.1 fun hn => hc (hl0 c hn)
  obtain ⟨t', a', hside⟩ := hy.exists_member_side hY hZ φ hφ hmem hl
  have hcside : L (Pi.single c 1) ∈ cornerSide V y t' a' := hside _ (mem_faceSet.2
    ⟨single_mem_stdSimplex ℝ _, fun i hi => by simp [show i ≠ c from fun e => hi (e ▸ hcl)]⟩)
  have huside : L u ∈ cornerSide V y t' a' := hside u (mem_faceSet.2 ⟨hs, hl0⟩)
  obtain ⟨hne, hwt⟩ := hh c (List.mem_flatten.2 ⟨l, hl, hcl⟩)
  have hLu : L u (h c) ≠ 0 := fun h0 => hne (hy.apply_eq_zero hmem hu hc h0)
  obtain ⟨b', hb'⟩ : h c ∈ range (V t') :=
    not_not.1 fun hn => hne ((hy.placed_spec hcside.1).1 _ hn)
  obtain ⟨b, hb⟩ : h c ∈ range (V t) := not_not.1 fun hn => hLu ((hy.placed_spec hz.1).1 _ hn)
  rw [← hb'] at hwt
  have hab' : ¬IsCrossed V y (V t' a') (V t' b') :=
    hy.not_isCrossed_of_mem hY hcside ⟨hcside.1, hwt⟩
  obtain ⟨w, hw, ew⟩ := huside.1
  have huw : L u ∈ cornerSide V y t' b' := by
    refine ⟨huside.1, ?_⟩
    rw [mem_ofPred_eq, ← ew, ← (hy.sideWeight_rel hY hw).1 hab', ew]
    exact huside.2
  exact ⟨hLu, b, hb, hy.not_isCrossed_of_mem hY hz ⟨hz.1, by
    rw [mem_ofPred_eq, hb, ← hb']; exact huw.2⟩⟩

end IsTargetCut

end LowDimensionalTopology.Tower

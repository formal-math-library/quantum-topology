/-
The chain round the cell of a corner.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.CornerPart
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.CornerSpokes
import Canon.Lemmas.Topology.ChainWinding

/-!
# The chain round a cell

The small triangles at a corner make up its cell.  Without the inner spokes their sides make a
chain, which avoids weights in general position and winds once round the points of the cell and
not at all round the others.

## Main definitions

* `Canon.ShadowRow.chainEnds`: the four pieces of the chain in a triangle.

## Main results

* `Canon.ShadowRow.notMem_segment_chainEnds`: the chain avoids the given points.
* `Canon.ShadowRow.IsSetting.sum_segTurn_chainEnds`: its windings.
-/

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open HandleCalculus HandleCalculus.LineField
open scoped Real

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}
  {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v : E} {t₀ t₁ t : Finset E}
  {hS : IsSpineComplex (restrict K X)} {ε : (restrict K X).RegionOrientation}
  {i₀ : Fin (sheetCorners hS t₀).card} {μ : Fin (sheetCorners hS t₀).card → ℝ}
  {q : Finset E → Fin 3 → E}

open Classical in
/-- The pieces of the chain in `t`, listed as `q t`: the two outer sides and the two spokes,
an inner spoke shrunk to its middle. -/
def chainEnds (hS : IsSpineComplex (restrict K X)) (t₀ : Finset E)
    (μ : Fin (sheetCorners hS t₀).card → ℝ) (v : E) (q : Finset E → Fin 3 → E) (t : Finset E) :
    Fin 4 → SheetSpace hS t₀ × SheetSpace hS t₀ :=
  ![(if (trianglesAt hS.finite ({v, q t 1} : Finset E)).card = 2 then
      sheetMark hS t₀ μ t {v, q t 1} else cornerLift hS t₀ t v, sheetMark hS t₀ μ t {v, q t 1}),
    (sheetMark hS t₀ μ t {v, q t 1}, sheetMark hS t₀ μ t t),
    (sheetMark hS t₀ μ t t, sheetMark hS t₀ μ t {q t 2, v}),
    (sheetMark hS t₀ μ t {q t 2, v},
      if (trianglesAt hS.finite ({q t 2, v} : Finset E)).card = 2 then
      sheetMark hS t₀ μ t {q t 2, v} else cornerLift hS t₀ t v)]

variable (ht₁ : t₁ ∈ sheet hS t₀) (hv : v ∈ t₁)
  (hi₀ : cornerLift hS t₀ t₁ v = Pi.single i₀ 1)
  (hq : ∀ t ∈ cornerTriangles hS t₀ t₁ v, (restrict K X).IsOrderedFace (q t) ∧
    Finset.univ.image (q t) = t ∧ ε.toFun (q t) = 1 ∧ q t 0 = v)
  (hμ : ∀ i, 0 < μ i)

include ht₁ hv hi₀ hq hμ

omit ht₁ hv in
/-- The indices of a listed triangle and its small triangles. -/
theorem exists_cellIndices (ht : t ∈ cornerTriangles hS t₀ t₁ v) :
    ∃ j l, i₀ ≠ j ∧ i₀ ≠ l ∧ j ≠ l ∧
      cornerLift hS t₀ t v = Pi.single i₀ 1 ∧
      sheetMark hS t₀ μ t {v, q t 1} = cellMark μ {i₀, j} ∧
      sheetMark hS t₀ μ t {q t 2, v} = cellMark μ {i₀, l} ∧
      sheetMark hS t₀ μ t t = cellMark μ {i₀, j, l} ∧
      t.image (cornerLift hS t₀ t) = {Pi.single i₀ 1, Pi.single j 1, Pi.single l 1} ∧
      (∀ y ∈ convexHull ℝ
          ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set (SheetSpace hS t₀)),
        ∀ k, k ≠ i₀ → k ≠ j → k ≠ l → y k = 0) ∧
      cellTriangle μ i₀ j l ⊆
        convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _) ∧
      cellTriangle μ i₀ l j ⊆
        convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _) := by
  classical
  obtain ⟨hts, hvt, he⟩ := mem_cornerTriangles.1 ht
  obtain ⟨hord, himg, -, hq0⟩ := hq t ht
  have hmem : ∀ i, q t i ∈ t := fun i =>
    himg.subset (Finset.mem_image_of_mem (q t) (Finset.mem_univ i))
  obtain ⟨ι, hι, hinj⟩ := exists_cornerIndices hts hvt
  have hιv : ι v = i₀ := single_injective ((hι v hvt).symm.trans (he.trans hi₀))
  have htri : t = {v, q t 1, q t 2} := by
    conv_lhs => rw [← himg]
    ext; simp [Fin.exists_fin_succ, eq_comm, hq0]
  have hne : ∀ i k, i ≠ k → ι (q t i) ≠ ι (q t k) := fun i k hik e =>
    hord.1.ne hik (hinj (hmem i) (hmem k) e)
  have h1 : i₀ ≠ ι (q t 1) := hιv ▸ hq0 ▸ hne 0 1 (by decide)
  have h2 : i₀ ≠ ι (q t 2) := hιv ▸ hq0 ▸ hne 0 2 (by decide)
  have hI : t.image ι = {i₀, ι (q t 1), ι (q t 2)} := by
    conv_lhs => rw [htri]
    simp [hιv]
  have hm : ∀ {u : Finset E}, u ⊆ t → sheetMark hS t₀ μ t u = cellMark μ (u.image ι) := fun hu => by
    rw [sheetMark, copyIndices_eq hu hι]
  have hu1 : ({v, q t 1} : Finset E) ⊆ t :=
    Finset.insert_subset hvt (Finset.singleton_subset_iff.2 (hmem 1))
  have hu2 : ({q t 2, v} : Finset E) ⊆ t :=
    Finset.insert_subset (hmem 2) (Finset.singleton_subset_iff.2 hvt)
  have em1 : sheetMark hS t₀ μ t {v, q t 1} = cellMark μ {i₀, ι (q t 1)} := by
    rw [hm hu1]; simp [hιv]
  have em2 : sheetMark hS t₀ μ t {q t 2, v} = cellMark μ {i₀, ι (q t 2)} := by
    rw [hm hu2, Finset.pair_comm]; simp [hιv]
  have emc : sheetMark hS t₀ μ t t = cellMark μ {i₀, ι (q t 1), ι (q t 2)} := by
    rw [hm subset_rfl, hI]
  have hcopy : ∀ {u : Finset E}, u ⊆ t → u.Nonempty → sheetMark hS t₀ μ t u ∈
      convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _) :=
    fun hu hne => convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image hu))
      (openFace_subset_convexHull _ (sheetMark_mem_openFace hμ hu hne hι))
  have hx : (Pi.single i₀ 1 : SheetSpace hS t₀) ∈
      convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _) :=
    subset_convexHull ℝ _ (Finset.mem_coe.2 (hιv ▸ hι v hvt ▸ Finset.mem_image_of_mem _ hvt))
  have hc1 := em1 ▸ hcopy hu1 (Finset.insert_nonempty _ _)
  have hc2 := em2 ▸ hcopy hu2 (Finset.insert_nonempty _ _)
  have hcc := emc ▸ hcopy subset_rfl ⟨v, hvt⟩
  refine ⟨ι (q t 1), ι (q t 2), h1, h2, hne 1 2 (by decide), hιv ▸ hι v hvt, em1, em2, emc, ?_,
    fun y hy k k0 k1 k2 => ((mem_copy_iff hts subset_rfl ⟨v, hvt⟩ hι).1 hy).2.2 k
      (by simp [hI, k0, k1, k2]), ?_, ?_⟩
  · conv_lhs => arg 2; rw [htri]
    simp [hι v hvt, hι _ (hmem 1), hι _ (hmem 2), hιv]
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro z (rfl | rfl | rfl) <;> assumption
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro z (rfl | rfl | rfl)
    · exact hx
    · exact hc2
    · rw [show ({i₀, ι (q t 2), ι (q t 1)} : Finset _) = {i₀, ι (q t 1), ι (q t 2)} by
        ext; simp; tauto]
      exact hcc

omit ht₁ hv in
/-- The points of the chain's pieces lie in the copy and in the cell. -/
theorem mem_chainEnds (ht : t ∈ cornerTriangles hS t₀ t₁ v) (k : Fin 4) {y : SheetSpace hS t₀}
    (hy : y ∈ segment ℝ (chainEnds hS t₀ μ v q t k).1 (chainEnds hS t₀ μ v q t k).2) :
    y ∈ convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _) ∧
      IsLargest μ i₀ y := by
  classical
  obtain ⟨j, l, hij, hil, hjl, ex, e1, e2, ec, -, -, hs1, hs2⟩ := exists_cellIndices hi₀ hq hμ ht
  have hcomm : ({i₀, l, j} : Finset (Fin (sheetCorners hS t₀).card)) = {i₀, j, l} := by
    ext; simp; tauto
  have key : y ∈ cellTriangle μ i₀ j l ∨ y ∈ cellTriangle μ i₀ l j := by
    have hsub : ∀ {a b : SheetSpace hS t₀} {i' j' l' : Fin (sheetCorners hS t₀).card},
        y ∈ segment ℝ a b →
        a ∈ ({Pi.single i' 1, cellMark μ {i', j'}, cellMark μ {i', j', l'}} :
          Set (SheetSpace hS t₀)) →
        b ∈ ({Pi.single i' 1, cellMark μ {i', j'}, cellMark μ {i', j', l'}} :
          Set (SheetSpace hS t₀)) →
        y ∈ cellTriangle μ i' j' l' := fun hy ha hb => segment_subset_convexHull ha hb hy
    fin_cases k
    · refine .inl (hsub hy ?_ ?_) <;> simp only [chainEnds] <;> dsimp
      · split_ifs <;> simp [ex, e1]
      · simp [e1]
    · refine .inl (hsub hy ?_ ?_) <;> simp [chainEnds, e1, ec]
    · refine .inr (hsub hy ?_ ?_) <;> simp [chainEnds, e2, ec, hcomm]
    · refine .inr (hsub hy ?_ ?_) <;> simp only [chainEnds] <;> dsimp
      · simp [e2]
      · split_ifs <;> simp [ex, e2]
  exact key.elim (fun hk => ⟨hs1 hk, isLargest_of_mem_cellTriangle hμ hij hil hjl hk⟩)
    fun hk => ⟨hs2 hk, isLargest_of_mem_cellTriangle hμ hil hij hjl.symm hk⟩

omit ht₁ hv hi₀ hq hμ in
/-- In a copy the coordinates add up to one. -/
theorem sum_eq_one_of_mem_copy (ht : t ∈ cornerTriangles hS t₀ t₁ v) {y : SheetSpace hS t₀}
    (hy : y ∈ convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _)) :
    ∑ k, y k = 1 :=
  (coords_spec (hull_subset_space ht hy)).2

omit ht₁ hv in
/-- The pieces lie in the part near the corner. -/
theorem segment_chainEnds_subset {η : ℝ} (hη : η ≤ μ i₀ / ∑ k, μ k)
    (ht : t ∈ cornerTriangles hS t₀ t₁ v) (k : Fin 4) :
    segment ℝ (chainEnds hS t₀ μ v q t k).1 (chainEnds hS t₀ μ v q t k).2 ⊆
      cornerPart hS t₀ i₀ η := fun y hy => by
  obtain ⟨hyt, hlarge⟩ := mem_chainEnds hi₀ hq hμ ht k hy
  exact ⟨hull_subset_space ht hyt,
    hη.trans (le_of_isLargest hμ (sum_eq_one_of_mem_copy ht hyt) hlarge)⟩

omit ht₁ hv in
/-- **The chain avoids points in general position off the boundary.** -/
theorem notMem_segment_chainEnds [FiniteDimensional ℝ E] {S : Finset (SheetSpace hS t₀)}
    (hgen : IsGenericWeight μ S) (ht : t ∈ cornerTriangles hS t₀ t₁ v) {x : SheetSpace hS t₀}
    (hx : x ∈ S) (hxB : x ∉ ((sheetSurface hS t₀).boundary 2).space) (k : Fin 4) :
    x ∉ segment ℝ (chainEnds hS t₀ μ v q t k).1 (chainEnds hS t₀ μ v q t k).2 := by
  classical
  obtain ⟨j, l, hij, hil, hjl, ex, e1, e2, ec, -, -, -, -⟩ := exists_cellIndices hi₀ hq hμ ht
  obtain ⟨hts, hvt, -⟩ := mem_cornerTriangles.1 ht
  obtain ⟨hord, himg, -, hq0⟩ := hq t ht
  have hmem : ∀ i, q t i ∈ t := fun i =>
    himg.subset (Finset.mem_image_of_mem (q t) (Finset.mem_univ i))
  have hzv : ∀ i, i ≠ 0 → q t i ≠ v := fun i hi e => hi (hord.1 (e.trans hq0.symm))
  -- two equal weighted coordinates that are positive are excluded
  have hno : ∀ {j' : Fin (sheetCorners hS t₀).card} {I : Finset (Fin (sheetCorners hS t₀).card)},
      i₀ ≠ j' → i₀ ∈ I → j' ∈ I → x ∉ segment ℝ (cellMark μ {i₀, j'}) (cellMark μ I) :=
    fun hne hi hj hm => by
      obtain ⟨hp, he⟩ := eq_of_mem_segment_cellMark hμ hne hi hj hm
      exact hgen.2 x hx _ _ hne hp he
  -- a singular spoke lies in the boundary
  have hspoke : ∀ i, i ≠ 0 → (trianglesAt hS.finite ({v, q t i} : Finset E)).card ≠ 2 →
      x ∉ segment ℝ (cornerLift hS t₀ t v) (sheetMark hS t₀ μ t {v, q t i}) := fun i hi h2 hm => by
    obtain ⟨ι, hι, -⟩ := exists_cornerIndices hts hvt
    refine hxB (mem_boundary_of_singularSpoke (hzv i hi) ht (hmem i) h2
      ((convex_convexHull ℝ _).segment_subset ?_ ?_ hm))
    · exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by simp)))
    · exact openFace_subset_convexHull _ (sheetMark_mem_openFace hμ
        (Finset.insert_subset hvt (Finset.singleton_subset_iff.2 (hmem i)))
        (Finset.insert_nonempty _ _) hι)
  intro hm
  fin_cases k <;> simp only [chainEnds] at hm <;> dsimp at hm
  · split_ifs at hm with h2
    · exact hno hij (Finset.mem_insert_self i₀ {j}) (by simp) (e1 ▸ hm)
    · exact hspoke 1 (by decide) h2 hm
  · exact hno hij (by simp) (by simp) (e1 ▸ ec ▸ hm)
  · rw [segment_symm, e2, ec] at hm
    exact hno hil (by simp) (by simp) hm
  · split_ifs at hm with h2
    · exact hno hil (Finset.mem_insert_self i₀ {l}) (by simp) (e2 ▸ hm)
    · rw [Finset.pair_comm] at h2
      rw [segment_symm, Finset.pair_comm] at hm
      exact hspoke 2 (by decide) h2 hm

omit ht₁ hv hi₀ hμ in
/-- The chain has the boundary values of the small triangles. -/
theorem sum_chainEnds {G : SheetSpace hS t₀ → ℂ} (φ : ℂ → ℂ → ℝ) (hφ : ∀ a b, φ b a = -φ a b) :
    ∑ τ : cornerTriangles hS t₀ t₁ v × Fin 4,
        φ (G (chainEnds hS t₀ μ v q τ.1 τ.2).1) (G (chainEnds hS t₀ μ v q τ.1 τ.2).2) =
      ∑ t ∈ cornerTriangles hS t₀ t₁ v,
        (φ (G (cornerLift hS t₀ t₁ v)) (G (sheetMark hS t₀ μ t {v, q t 1})) +
          φ (G (sheetMark hS t₀ μ t {v, q t 1})) (G (sheetMark hS t₀ μ t t)) +
          φ (G (sheetMark hS t₀ μ t t)) (G (cornerLift hS t₀ t₁ v)) +
          (φ (G (cornerLift hS t₀ t₁ v)) (G (sheetMark hS t₀ μ t t)) +
            φ (G (sheetMark hS t₀ μ t t)) (G (sheetMark hS t₀ μ t {q t 2, v})) +
            φ (G (sheetMark hS t₀ μ t {q t 2, v})) (G (cornerLift hS t₀ t₁ v)))) := by
  classical
  have h0 : ∀ a, φ a a = 0 := fun a => by have := hφ a a; linarith
  have key := sum_innerSpokes_eq hq (μ := μ) (fun z => φ (G (cornerLift hS t₀ t₁ v)) (G z))
  rw [Finset.sum_filter, Finset.sum_filter, ← sub_eq_zero, ← Finset.sum_sub_distrib] at key
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_coe_sort (cornerTriangles hS t₀ t₁ v) fun t => ∑ k : Fin 4,
    φ (G (chainEnds hS t₀ μ v q t k).1) (G (chainEnds hS t₀ μ v q t k).2)).trans ?_
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero, ← Finset.sum_neg_distrib, ← key]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have he := (mem_cornerTriangles.1 hτ).2.2
  simp only [Fin.sum_univ_four, chainEnds, Matrix.cons_val, he]
  split_ifs <;> (try simp only [h0]) <;>
    linarith [hφ (G (cornerLift hS t₀ t₁ v)) (G (sheetMark hS t₀ μ τ {q τ 2, v})),
      hφ (G (cornerLift hS t₀ t₁ v)) (G (sheetMark hS t₀ μ τ τ))]

variable [FiniteDimensional ℝ E] (h : IsSetting oW X T K g)
  (hF : IsSectorFrame hS ε (g v) κ A v t₁) {η : ℝ} (hη : η ≤ μ i₀ / ∑ k, μ k)
  (hinj : InjOn (cornerMap hS t₀ A (g v)) (cornerPart hS t₀ i₀ η))

include h hF hη hinj

open Classical in
/-- **The windings of the chain.**  Round a point in general position off the boundary it winds
once when the point is in the cell of the corner, and not otherwise. -/
theorem IsSetting.sum_segTurn_chainEnds {S : Finset (SheetSpace hS t₀)}
    (hgen : IsGenericWeight μ S) {x : SheetSpace hS t₀} (hx : x ∈ S)
    (hxη : x ∈ cornerPart hS t₀ i₀ η)
    (hxB : x ∉ ((sheetSurface hS t₀).boundary 2).space) :
    ∑ τ : cornerTriangles hS t₀ t₁ v × Fin 4,
        Complex.segTurn (fun z => z - cornerMap hS t₀ A (g v) x)
          (cornerMap hS t₀ A (g v) (chainEnds hS t₀ μ v q τ.1 τ.2).1)
          (cornerMap hS t₀ A (g v) (chainEnds hS t₀ μ v q τ.1 τ.2).2) =
      if IsLargest μ i₀ x then 2 * π else 0 := by
  set G := cornerMap hS t₀ A (g v)
  let a : cornerTriangles hS t₀ t₁ v × Bool → ℂ := fun _ => G (cornerLift hS t₀ t₁ v)
  let b : cornerTriangles hS t₀ t₁ v × Bool → ℂ := fun τ =>
    if τ.2 then G (sheetMark hS t₀ μ τ.1 {v, q τ.1 1}) else G (sheetMark hS t₀ μ τ.1 τ.1)
  let c : cornerTriangles hS t₀ t₁ v × Bool → ℂ := fun τ =>
    if τ.2 then G (sheetMark hS t₀ μ τ.1 τ.1) else G (sheetMark hS t₀ μ τ.1 {q τ.1 2, v})
  have hchain : ∀ φ : ℂ → ℂ → ℝ, (∀ u w, φ w u = -φ u w) →
      ∑ τ : cornerTriangles hS t₀ t₁ v × Fin 4,
          φ (G (chainEnds hS t₀ μ v q τ.1 τ.2).1) (G (chainEnds hS t₀ μ v q τ.1 τ.2).2) =
        ∑ τ, (φ (a τ) (b τ) + φ (b τ) (c τ) + φ (c τ) (a τ)) := fun φ hφ => by
    rw [sum_chainEnds hq φ hφ, Fintype.sum_prod_type, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun τ _ => by simp [a, b, c]
  -- each small triangle is the image of a cell triangle
  choose J L hd using fun τ : cornerTriangles hS t₀ t₁ v => exists_cellIndices hi₀ hq hμ τ.2
  choose ψ hψ using fun τ : cornerTriangles hS t₀ t₁ v => h.exists_affine_cornerMap (A := A) τ.2
  let jj : cornerTriangles hS t₀ t₁ v × Bool → Fin (sheetCorners hS t₀).card := fun τ =>
    if τ.2 then J τ.1 else L τ.1
  let ll : cornerTriangles hS t₀ t₁ v × Bool → Fin (sheetCorners hS t₀).card := fun τ =>
    if τ.2 then L τ.1 else J τ.1
  have hne : ∀ τ, i₀ ≠ jj τ ∧ i₀ ≠ ll τ ∧ jj τ ≠ ll τ := fun τ => by
    obtain ⟨h1, h2, h3, -⟩ := hd τ.1
    rcases τ with ⟨τ, _ | _⟩
    exacts [⟨h2, h1, h3.symm⟩, ⟨h1, h2, h3⟩]
  have hsub : ∀ τ : cornerTriangles hS t₀ t₁ v × Bool, cellTriangle μ i₀ (jj τ) (ll τ) ⊆
      convexHull ℝ (((τ.1 : Finset E).image (cornerLift hS t₀ τ.1) :
        Finset (SheetSpace hS t₀)) : Set _) := fun τ => by
    obtain ⟨-, -, -, -, -, -, -, -, -, hs1, hs2⟩ := hd τ.1
    rcases τ with ⟨τ, _ | _⟩
    exacts [hs2, hs1]
  have hpart : ∀ τ, cellTriangle μ i₀ (jj τ) (ll τ) ⊆ cornerPart hS t₀ i₀ η := fun τ y hy =>
    ⟨hull_subset_space τ.1.2 (hsub τ hy), hη.trans (le_of_isLargest hμ
      (sum_eq_one_of_mem_copy τ.1.2 (hsub τ hy))
      (isLargest_of_mem_cellTriangle hμ (hne τ).1 (hne τ).2.1 (hne τ).2.2 hy))⟩
  have hval : ∀ τ : cornerTriangles hS t₀ t₁ v × Bool, a τ = ψ τ.1 (Pi.single i₀ 1) ∧
      (τ.2 = true → b τ = ψ τ.1 (cellMark μ {i₀, jj τ}) ∧
        c τ = ψ τ.1 (cellMark μ {i₀, jj τ, ll τ})) ∧
      (τ.2 = false → b τ = ψ τ.1 (cellMark μ {i₀, jj τ, ll τ}) ∧
        c τ = ψ τ.1 (cellMark μ {i₀, jj τ})) := fun τ => by
    obtain ⟨-, -, -, ex, e1, e2, ec, -, -, hs1, hs2⟩ := hd τ.1
    have hx : a τ = ψ τ.1 (Pi.single i₀ 1) := by
      simp only [a]
      rw [hi₀]
      exact hψ τ.1 (hs1 (subset_convexHull ℝ _ (Set.mem_insert _ _)))
    have hm1 := hψ τ.1 (hs1 (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    have hm2 := hψ τ.1 (hs2 (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    have hmc := hψ τ.1 (hs1 (subset_convexHull ℝ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    have hcomm : ({i₀, L τ.1, J τ.1} : Finset (Fin (sheetCorners hS t₀).card)) =
        {i₀, J τ.1, L τ.1} := by ext; simp; tauto
    refine ⟨hx, fun hb => ?_, fun hb => ?_⟩
    · simp only [b, c, jj, ll, hb, if_true, e1, ec]
      exact ⟨hm1, hmc⟩
    · simp only [b, c, jj, ll, hb, Bool.false_eq_true, if_false, e2, ec, hcomm]
      exact ⟨hmc, hm2⟩
  have himg : ∀ τ, convexHull ℝ {a τ, b τ, c τ} = G '' cellTriangle μ i₀ (jj τ) (ll τ) :=
      fun τ => by
    rw [((hψ τ.1).mono (hsub τ)).image_eq, cellTriangle, AffineMap.image_convexHull,
      image_insert_eq, image_insert_eq, image_singleton, (hval τ).1]
    cases hb : τ.2
    · rw [((hval τ).2.2 hb).1, ((hval τ).2.2 hb).2, Set.pair_comm]
    · rw [((hval τ).2.1 hb).1, ((hval τ).2.1 hb).2]
  have hoff : ∀ τ : cornerTriangles hS t₀ t₁ v × Fin 4, G x ∉ segment ℝ
      (G (chainEnds hS t₀ μ v q τ.1 τ.2).1) (G (chainEnds hS t₀ μ v q τ.1 τ.2).2) := fun τ hm => by
    rw [segment_eq_image_lineMap] at hm
    obtain ⟨θ, hθ, e⟩ := hm
    have h1 := (mem_chainEnds hi₀ hq hμ τ.1.2 τ.2 (left_mem_segment ℝ _ _)).1
    have h2 := (mem_chainEnds hi₀ hq hμ τ.1.2 τ.2 (right_mem_segment ℝ _ _)).1
    rw [← h.cornerMap_lineMap τ.1.2 h1 h2 hθ] at e
    have hseg := (segment_eq_image_lineMap ℝ (chainEnds hS t₀ μ v q τ.1 τ.2).1
      (chainEnds hS t₀ μ v q τ.1 τ.2).2).symm.subset (mem_image_of_mem _ hθ)
    exact notMem_segment_chainEnds hi₀ hq hμ hgen τ.1.2 hx hxB τ.2
      (hinj (segment_chainEnds_subset hi₀ hq hμ hη τ.1.2 τ.2 hseg) hxη e ▸ hseg)
  split_ifs with hlarge
  · -- the point is in one of the small triangles
    have hxs := (coords_spec hxη.1).2
    have hxpos : 0 < x i₀ := lt_of_lt_of_le
      (div_pos (hμ i₀) (Finset.sum_pos (fun k _ => hμ k) ⟨i₀, Finset.mem_univ i₀⟩))
      (le_of_isLargest hμ hxs hlarge)
    obtain ⟨t, ht, hxt⟩ := exists_cornerTriangle ht₁ hv hi₀ hxpos
      (show x ∈ cornerPart hS t₀ i₀ (x i₀) from ⟨hxη.1, le_refl (x i₀)⟩)
    obtain ⟨hij, hil, hjl, -, -, -, -, -, hsupp, -, -⟩ := hd ⟨t, ht⟩
    have hsum : x i₀ + x (J ⟨t, ht⟩) + x (L ⟨t, ht⟩) = 1 := by
      rw [← hxs, ← Finset.sum_subset (Finset.subset_univ {i₀, J ⟨t, ht⟩, L ⟨t, ht⟩})
        fun k _ hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact hsupp x hxt k hk.1 hk.2.1 hk.2.2,
        Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl, add_assoc]
    have h0 := (coords_spec hxη.1).1
    obtain ⟨bb, hbb⟩ : ∃ bb : Bool, x (ll (⟨t, ht⟩, bb)) * μ (jj (⟨t, ht⟩, bb)) ≤
        x (jj (⟨t, ht⟩, bb)) * μ (ll (⟨t, ht⟩, bb)) :=
      (le_total (x (L ⟨t, ht⟩) * μ (J ⟨t, ht⟩)) (x (J ⟨t, ht⟩) * μ (L ⟨t, ht⟩))).elim
        (fun hle => ⟨true, hle⟩) fun hle => ⟨false, hle⟩
    refine Complex.sum_segTurn_chain_eq (a := a) (b := b) (c := c) hchain ?_ ?_ hoff
      (i := (⟨t, ht⟩, bb)) ?_
    · rintro ⟨τ, _ | _⟩
      all_goals
        obtain ⟨g1, g2, g3, g4⟩ := hq τ τ.2
        obtain ⟨hd1, hd2⟩ := h.cellTriangle_det_pos ht₁ hv hF hμ τ.2 g1 g2 g3 g4
        rw [(mem_cornerTriangles.1 τ.2).2.2] at hd1 hd2
      exacts [hd2, hd1]
    · intro τ τ' hττ α β γ hα hβ hγ hs hmem
      rw [himg] at hmem
      obtain ⟨z, hz, hzG⟩ := hmem
      obtain ⟨β', γ', hβ', hγ', hs', hy⟩ : ∃ β' γ' : ℝ, 0 < β' ∧ 0 < γ' ∧ α + β' + γ' = 1 ∧
          α • a τ + β • b τ + γ • c τ = ψ τ.1 (α • Pi.single i₀ 1 +
            β' • cellMark μ {i₀, jj τ} + γ' • cellMark μ {i₀, jj τ, ll τ}) := by
        cases hb : τ.2
        · refine ⟨γ, β, hγ, hβ, by linarith, ?_⟩
          rw [(hval τ).1, ((hval τ).2.2 hb).1, ((hval τ).2.2 hb).2,
            map_comb _ _ _ _ (by linarith)]
          abel
        · refine ⟨β, γ, hβ, hγ, hs, ?_⟩
          rw [(hval τ).1, ((hval τ).2.1 hb).1, ((hval τ).2.1 hb).2, map_comb _ _ _ _ hs]
      have hcell : α • Pi.single i₀ 1 + β' • cellMark μ {i₀, jj τ} +
          γ' • cellMark μ {i₀, jj τ, ll τ} ∈ cellTriangle μ i₀ (jj τ) (ll τ) := by
        have := (convex_convexHull ℝ ({Pi.single i₀ (1 : ℝ), cellMark μ {i₀, jj τ},
          cellMark μ {i₀, jj τ, ll τ}} : Set (SheetSpace hS t₀))).sum_mem (t := Finset.univ)
          (w := ![α, β', γ']) (z := ![Pi.single i₀ (1 : ℝ), cellMark μ {i₀, jj τ},
            cellMark μ {i₀, jj τ, ll τ}])
          (fun k _ => by fin_cases k <;> simp [hα.le, hβ'.le, hγ'.le])
          (by simpa [Fin.sum_univ_three] using hs')
          fun k _ => subset_convexHull ℝ _ (by fin_cases k <;> simp)
        simpa [cellTriangle, Fin.sum_univ_three] using this
      rw [hy, ← hψ τ.1 (hsub τ hcell)] at hzG
      refine notMem_cellTriangle hμ (hne τ).1 (hne τ).2.1 (hne τ).2.2 (hne τ').1 (hne τ').2.1
        (hne τ').2.2 (fun e => hττ ?_) hα hβ' hγ' (hinj (hpart τ' hz) (hpart τ hcell) hzG ▸ hz)
      -- equal index triples give equal triangles
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨d1, d2, d3, -, -, -, -, him, -, -, -⟩ := hd τ.1
      obtain ⟨-, -, -, -, -, -, -, him', -, -, -⟩ := hd τ'.1
      obtain ⟨τ, bτ⟩ := τ
      obtain ⟨τ', bτ'⟩ := τ'
      have htt : τ = τ' := Subtype.ext (by
        rw [← image_sheetProj_image (mem_cornerTriangles.1 τ.2).1 subset_rfl,
          ← image_sheetProj_image (mem_cornerTriangles.1 τ'.2).1 subset_rfl, him, him']
        congr 1
        cases bτ <;> cases bτ' <;> simp [jj, ll] at e <;> simp [e.1, e.2, Finset.pair_comm])
      subst htt
      cases bτ <;> cases bτ' <;> simp [jj, ll, d3, d3.symm] at e ⊢
    · rw [himg]
      refine mem_image_of_mem _ ((mem_cellTriangle_iff hμ (hne _).1 (hne _).2.1 (hne _).2.2).2
        ⟨?_, ?_, h0 _, hbb, hlarge _⟩)
      · intro k k0 k1 k2
        refine hsupp x hxt k k0 ?_ ?_ <;> cases bb <;> assumption
      · cases bb
        · simp only [jj, ll, Bool.false_eq_true, if_false]
          linarith
        · exact hsum
  · refine Complex.sum_segTurn_chain_eq_zero (a := a) (b := b) (c := c) hchain hoff fun τ hm => ?_
    rw [himg] at hm
    obtain ⟨z, hz, hzG⟩ := hm
    exact hlarge (hinj (hpart τ hz) hxη hzG ▸
      isLargest_of_mem_cellTriangle hμ (hne τ).1 (hne τ).2.1 (hne τ).2.2 hz)

end Canon.ShadowRow

end

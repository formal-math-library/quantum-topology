/-
A convex polygon carried onto a triangle.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.CellMaps
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.LabelledRim

/-!
# The fan of a polygon

The model polygon with `n` corners is carried onto a triangle by a cell map with `n` pieces that
is affine on each side: the greatest corner goes to the apex and the others, in their order, onto
the opposite side.

## Main definitions

* `LowDimensionalTopology.Tower.fanBasis`: the triangle.

## Main results

* `LowDimensionalTopology.Tower.exists_cellMap_fan`, `LowDimensionalTopology.Tower.iUnion_fanSides`.
-/

open Set
open Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The point over a number on the side opposite the apex. -/
def fanPoint (x : ℝ) : Fin 2 → ℝ :=
  ![x, 1]

/-- Fan points form segments. -/
theorem fanPoint_mem_segment {a b x : ℝ} (hab : a ≤ b) :
    fanPoint x ∈ segment ℝ (fanPoint a) (fanPoint b) ↔ x ∈ Icc a b := by
  rw [← segment_eq_Icc hab]
  refine ⟨fun ⟨r, s, hr, hs, hrs, h⟩ => ⟨r, s, hr, hs, hrs, ?_⟩,
    fun ⟨r, s, hr, hs, hrs, h⟩ => ⟨r, s, hr, hs, hrs, ?_⟩⟩
  · simpa [fanPoint] using congrFun h 0
  · funext i
    fin_cases i <;> simp [fanPoint, ← h, hrs]

/-- The segment between two fan points. -/
theorem segment_fanPoint {a b : ℝ} (hab : a ≤ b) :
    segment ℝ (fanPoint a) (fanPoint b) = fanPoint '' Icc a b := by
  refine Subset.antisymm (fun z hz => ?_) fun z ⟨x, hx, hz⟩ =>
    hz ▸ (fanPoint_mem_segment hab).2 hx
  have hz' : z = fanPoint (z 0) := by
    obtain ⟨r, s, -, -, hrs, rfl⟩ := hz
    funext i
    fin_cases i <;> simp [fanPoint, hrs]
  exact ⟨z 0, (fanPoint_mem_segment hab).1 (hz' ▸ hz), hz'.symm⟩

/-- The apex and two different fan points are independent. -/
theorem affineIndependent_fan {a b : ℝ} (hab : a ≠ b) :
    AffineIndependent ℝ ![fanPoint a, fanPoint b, (0 : Fin 2 → ℝ)] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw h i
  rw [Finset.univ.weightedVSub_eq_linear_combination hw] at h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp [Fin.sum_univ_three, fanPoint] at h₀ h₁
  rw [Fin.sum_univ_three] at hw
  have e₀ : w 0 * (a - b) = 0 := by linear_combination h₀ - b * h₁
  have hw₀ := (mul_eq_zero.1 e₀).resolve_right (sub_ne_zero.2 hab)
  fin_cases i <;> simp <;> linarith

/-- The triangle of the fan over the numbers from `a` to `b`. -/
def fanBasis {a b : ℝ} (hab : a ≠ b) : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ) :=
  ⟨![fanPoint a, fanPoint b, 0], affineIndependent_fan hab,
    (affineIndependent_fan hab).affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩

/-- The corners of the triangle of the fan, as a set. -/
theorem range_fan (a b : ℝ) :
    range ![fanPoint a, fanPoint b, (0 : Fin 2 → ℝ)] = {fanPoint a, fanPoint b, 0} := by
  ext z
  simp
  tauto

/-- The second greatest of the numbers. -/
theorem exists_second {S : Finset ℝ} {o : ℝ} (ho : ∀ x ∈ S, x ≤ o) (hcard : 2 ≤ S.card) :
    ∃ p ∈ S, p < o ∧ ∀ x ∈ S, x ≠ o → x ≤ p := by
  classical
  have hne : (S.erase o).Nonempty := by
    refine Finset.card_pos.1 ?_
    have := Finset.pred_card_le_card_erase (a := o) (s := S)
    omega
  obtain ⟨h₁, h₂⟩ := Finset.mem_erase.1 ((S.erase o).max'_mem hne)
  exact ⟨_, h₂, lt_of_le_of_ne (ho _ h₂) h₁, fun x hx hxo =>
    Finset.le_max' _ x (Finset.mem_erase.2 ⟨hxo, hx⟩)⟩

/-- **The fan.**  The model polygon goes onto the triangle, affinely on each side. -/
theorem exists_cellMap_fan (n : ℕ) : ∀ {S : Finset ℝ} {a p o : ℝ}, S.card = n → a ∈ S → p ∈ S →
    o ∈ S → a < p → p < o → (∀ x ∈ S, a ≤ x ∧ (x ≤ p ∨ x = o)) →
    ∃ f, IsCellMap n f (modelPolygon S) (convexHull ℝ {fanPoint a, fanPoint p, 0}) ∧
      ∀ x y, IsCyclicSide S x y → ∀ θ ∈ Icc (0 : ℝ) 1,
        f (AffineMap.lineMap (parabolaVertex x) (parabolaVertex y) θ) =
          AffineMap.lineMap (fanPoint x) (if y = o then 0 else fanPoint y) θ := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S a p o hn ha hp ho hap hpo hS
  have hne : ∀ x ∈ S, x ≠ o → x ≤ p := fun x hx h => (hS x hx).2.resolve_right h
  -- the next number after the least
  obtain ⟨b, hbp, hab, hnext⟩ := exists_next ha hp hap
  have hbo : b < o := hbp.trans_lt hpo
  have hao : a < o := hab.2.2.1.trans hbo
  -- the triangle at the least corner
  have hW := bijOn_parabolaWeights hab.2.2.1.ne hao.ne hbo.ne
  have hfi := affineIndependent_fan hab.2.2.1.ne
  have f₀ : IsCellMap 1 (simplexMap ![fanPoint a, fanPoint b, 0] ∘ parabolaWeights a b o)
      (modelPolygon {a, b, o}) (convexHull ℝ {fanPoint a, fanPoint b, 0}) := by
    have h := (isCellMap_affine _ (bijOn_simplexMap hfi)).comp (isCellMap_affine _ hW)
    rw [range_fan] at h
    exact h
  have hline : ∀ (i j : Fin 3) (θ : ℝ),
      (simplexMap ![fanPoint a, fanPoint b, 0] ∘ parabolaWeights a b o)
        (AffineMap.lineMap (![parabolaVertex a, parabolaVertex b, parabolaVertex o] i)
          (![parabolaVertex a, parabolaVertex b, parabolaVertex o] j) θ) =
        AffineMap.lineMap (![fanPoint a, fanPoint b, 0] i) (![fanPoint a, fanPoint b, 0] j) θ :=
    fun i j θ => by
      rw [Function.comp_apply, parabolaWeights_lineMap hab.2.2.1.ne hao.ne hbo.ne,
        simplexMap_lineMap]
  rcases eq_or_lt_of_le hbp with rfl | hbp'
  · -- a triangle
    have hS3 : (S : Set ℝ) = {a, b, o} := by
      refine Subset.antisymm (fun x hx => ?_) (by simp [insert_subset_iff, ha, hp, ho])
      rcases (hS x hx).2 with h | h
      · rcases hnext x hx with h' | h'
        · exact Or.inl (h'.antisymm (hS x hx).1)
        · exact Or.inr (Or.inl (h.antisymm h'))
      · exact Or.inr (Or.inr h)
    refine ⟨_, hS3 ▸ f₀.mono (hn ▸ Finset.card_pos.2 ⟨a, ha⟩), fun x y hxy θ _ => ?_⟩
    have hx : x ∈ ({a, b, o} : Set ℝ) := hS3 ▸ Finset.mem_coe.2 hxy.1
    have hy : y ∈ ({a, b, o} : Set ℝ) := hS3 ▸ Finset.mem_coe.2 hxy.2.1
    have hlt := hxy.2.2.1
    simp only [mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | linarith
      | simpa [hbo.ne] using hline 0 1 θ
      | simpa using hline 0 2 θ
      | simpa using hline 1 2 θ
  -- the polygon without it
  set S' := S.erase a with hS'
  have hb' : b ∈ S' := Finset.mem_erase.2 ⟨hab.2.2.1.ne', hab.2.1⟩
  have hlow : ∀ x ∈ S', b ≤ x := fun x hx => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_erase.1 hx
    exact (hnext x h₂).resolve_left fun h => h₁ (h.antisymm (hS x h₂).1)
  have hhigh : ∀ x ∈ S, x ≤ o := fun x hx =>
    (hS x hx).2.elim (fun h => h.trans hpo.le) le_of_eq
  obtain ⟨f, hf, hfs⟩ := ih (n - 1) (by have := Finset.card_pos.2 ⟨a, ha⟩; omega)
    (S := S') (a := b) (p := p) (o := o) (by rw [hS', Finset.card_erase_of_mem ha, hn]) hb'
    (Finset.mem_erase.2 ⟨hap.ne', hp⟩) (Finset.mem_erase.2 ⟨hao.ne', ho⟩) hbp' hpo
    fun x hx => ⟨hlow x hx, (hS x (Finset.mem_of_mem_erase hx)).2⟩
  have hcoe : (S' : Set ℝ) = (S : Set ℝ) \ {a} := Finset.coe_erase a S
  rw [hcoe] at hf
  have hsplit := modelPolygon_first (S := (S : Set ℝ)) ha hab.2.1 ho hab.2.2.1 hbo fun c hc =>
    (hnext c hc).imp (fun h => h.antisymm (hS c hc).1) fun h => ⟨h, hhigh c hc⟩
  have hside : IsCyclicSide S' b o := ⟨hb', Finset.mem_erase.2 ⟨hao.ne', ho⟩, hbo,
    Or.inr fun x hx => ⟨hlow x hx, hhigh x (Finset.mem_of_mem_erase hx)⟩⟩
  have hcommon : ∀ θ ∈ Icc (0 : ℝ) 1,
      f (AffineMap.lineMap (parabolaVertex b) (parabolaVertex o) θ) =
        AffineMap.lineMap (fanPoint b) 0 θ := fun θ hθ => by
    simpa using hfs b o hside θ hθ
  have hmeet : convexHull ℝ {fanPoint b, fanPoint p, (0 : Fin 2 → ℝ)} ∩
      convexHull ℝ {fanPoint a, fanPoint b, 0} ⊆ segment ℝ (fanPoint b) 0 := by
    rintro z ⟨h₁, h₂⟩
    let φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0 - b • LinearMap.proj 1
    have hu : 0 ≤ φ z := convexHull_min (t := φ ⁻¹' Ici 0)
      (by simp [insert_subset_iff, φ, fanPoint]; linarith)
      ((convex_Ici 0).linear_preimage φ) h₁
    have hl : φ z ≤ 0 := convexHull_min (t := φ ⁻¹' Iic 0)
      (by simp [insert_subset_iff, φ, fanPoint]; linarith [hab.2.2.1])
      ((convex_Iic 0).linear_preimage φ) h₂
    let ψ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    have h01 : ψ z ∈ Icc (0 : ℝ) 1 := convexHull_min (t := ψ ⁻¹' Icc 0 1)
      (by simp [insert_subset_iff, ψ, fanPoint]) ((convex_Icc 0 1).linear_preimage ψ) h₁
    refine ⟨z 1, 1 - z 1, h01.1, by have := h01.2; simp [ψ] at this; linarith, by ring, ?_⟩
    have hz : z 0 - b * z 1 = 0 := by simp [φ] at hu hl; linarith
    funext i
    fin_cases i <;> simp [fanPoint] <;> linarith
  obtain ⟨j, hj, hj₁, hj₂⟩ := IsCellMap.exists_union hf f₀
    (isClosed_modelPolygon (S.finite_toSet.subset sdiff_subset))
    (isClosed_modelPolygon (Set.toFinite _))
    (fun z hz => by
      have hz' := hsplit.2 hz
      rw [segment_eq_image_lineMap] at hz'
      obtain ⟨θ, hθ, rfl⟩ := hz'
      rw [hcommon θ hθ]
      simpa using (hline 1 2 θ).symm)
    (fun z hz => by
      have hz' := hmeet hz
      rw [segment_eq_image_lineMap] at hz'
      obtain ⟨θ, hθ, rfl⟩ := hz'
      have hmem : ∀ T : Set ℝ, b ∈ T → o ∈ T →
          AffineMap.lineMap (parabolaVertex b) (parabolaVertex o) θ ∈ modelPolygon T :=
        fun T h₁ h₂ => (convex_convexHull ℝ _).lineMap_mem
          (subset_convexHull ℝ _ (mem_image_of_mem _ h₁))
          (subset_convexHull ℝ _ (mem_image_of_mem _ h₂)) hθ
      exact ⟨_, ⟨hmem _ ⟨hab.2.1, hab.2.2.1.ne'⟩ ⟨ho, hao.ne'⟩, hmem _ (by simp) (by simp)⟩,
        hcommon θ hθ⟩)
  rw [← hsplit.1] at hj
  have hhull : convexHull ℝ {fanPoint b, fanPoint p, (0 : Fin 2 → ℝ)} ∪
      convexHull ℝ {fanPoint a, fanPoint b, 0} = convexHull ℝ {fanPoint a, fanPoint p, 0} := by
    have hbseg : fanPoint b ∈ convexHull ℝ {fanPoint a, fanPoint p, (0 : Fin 2 → ℝ)} :=
      segment_subset_convexHull (by simp) (by simp)
        ((fanPoint_mem_segment hap.le).2 ⟨hab.2.2.1.le, hbp⟩)
    have h1 : ∀ x ∈ ({fanPoint a, fanPoint p, 0} : Set (Fin 2 → ℝ)),
        x ∈ convexHull ℝ {fanPoint a, fanPoint p, (0 : Fin 2 → ℝ)} :=
      fun x hx => subset_convexHull ℝ _ hx
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · exact convexHull_min (by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨hbseg, h1 _ (by simp), h1 _ (by simp)⟩) (convex_convexHull ℝ _)
    · exact convexHull_min (by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨h1 _ (by simp), hbseg, h1 _ (by simp)⟩) (convex_convexHull ℝ _)
    · -- a point of the big triangle is on one side of the segment from the apex
      intro z hz
      rw [← range_fan] at hz
      obtain ⟨u, hu, rfl⟩ := (bijOn_simplexMap (affineIndependent_fan hap.ne)).surjOn hz
      have hu0 := hu.1
      have hu1 := hu.2
      rw [show simplexMap ![fanPoint a, fanPoint p, 0] u =
          u 0 • fanPoint a + u 1 • fanPoint p + u 2 • (0 : Fin 2 → ℝ) by
        simp [simplexMap_apply, Fin.sum_univ_three]]
      have key : ∀ (c d : ℝ) (r s : ℝ), 0 ≤ r → 0 ≤ s → r + s ≤ 1 →
          r • fanPoint c + s • fanPoint d ∈ convexHull ℝ {fanPoint c, fanPoint d, 0} :=
        fun c d r s hr hs hrs => by
          have := (convex_convexHull ℝ {fanPoint c, fanPoint d, (0 : Fin 2 → ℝ)}).sum_mem
            (t := Finset.univ) (w := ![r, s, 1 - r - s]) (z := ![fanPoint c, fanPoint d, 0])
            (fun i _ => by fin_cases i <;> simp <;> linarith)
            (by simp [Fin.sum_univ_three]) (fun i _ => subset_convexHull ℝ _ (by
              fin_cases i <;> simp))
          simpa [Fin.sum_univ_three] using this
      rw [Fin.sum_univ_three] at hu1
      have := hu0 0
      have := hu0 1
      have := hu0 2
      rcases le_total (b * (u 0 + u 1)) (u 0 * a + u 1 * p) with hge | hge
      · refine Or.inl ?_
        have hpb : (0 : ℝ) < p - b := sub_pos.2 hbp'
        have e : u 0 • fanPoint a + u 1 • fanPoint p + u 2 • (0 : Fin 2 → ℝ) =
            ((u 0 * (p - a)) / (p - b)) • fanPoint b +
              ((u 0 * a + u 1 * p - b * (u 0 + u 1)) / (p - b)) • fanPoint p := by
          funext i
          fin_cases i <;> simp [fanPoint] <;> field_simp <;> ring
        rw [e]
        refine key b p _ _ (div_nonneg (mul_nonneg (hu0 0) (by linarith)) hpb.le)
          (div_nonneg (by linarith) hpb.le) ?_
        rw [← add_div, div_le_one hpb]
        nlinarith
      · refine Or.inr ?_
        have hba : (0 : ℝ) < b - a := sub_pos.2 hab.2.2.1
        have e : u 0 • fanPoint a + u 1 • fanPoint p + u 2 • (0 : Fin 2 → ℝ) =
            ((b * (u 0 + u 1) - (u 0 * a + u 1 * p)) / (b - a)) • fanPoint a +
              ((u 1 * (p - a)) / (b - a)) • fanPoint b := by
          funext i
          fin_cases i <;> simp [fanPoint] <;> field_simp <;> ring
        rw [e]
        refine key a b _ _ (div_nonneg (by linarith) hba.le)
          (div_nonneg (mul_nonneg (hu0 1) (by linarith)) hba.le) ?_
        rw [← add_div, div_le_one hba]
        nlinarith
  rw [hhull] at hj
  refine ⟨j, hj.mono (by have := Finset.card_pos.2 ⟨a, ha⟩; omega), fun x y hxy θ hθ => ?_⟩
  have hmem : ∀ T : Set ℝ, x ∈ T → y ∈ T →
      AffineMap.lineMap (parabolaVertex x) (parabolaVertex y) θ ∈ modelPolygon T :=
    fun T h₁ h₂ => (convex_convexHull ℝ _).lineMap_mem
      (subset_convexHull ℝ _ (mem_image_of_mem _ h₁))
      (subset_convexHull ℝ _ (mem_image_of_mem _ h₂)) hθ
  by_cases hxa : x = a
  · subst hxa
    -- the side to the next corner or the one to the apex
    have hy : y = b ∨ y = o := by
      rcases hxy.2.2.2 with h | h
      · exact Or.inl (((h b hab.2.1).resolve_left hab.2.2.1.not_ge).antisymm
          ((hnext y hxy.2.1).resolve_left hxy.2.2.1.not_ge))
      · exact Or.inr ((hhigh y hxy.2.1).antisymm (h o ho).2)
    rcases hy with rfl | rfl
    · rw [hj₂ (hmem _ (by simp) (by simp))]
      simpa [hbo.ne] using hline 0 1 θ
    · rw [hj₂ (hmem _ (by simp) (by simp))]
      simpa using hline 0 2 θ
  · have hya : y ≠ a := fun h => (h ▸ hxy.2.2.1).not_ge (hS x hxy.1).1
    have hx' : x ∈ S' := Finset.mem_erase.2 ⟨hxa, hxy.1⟩
    have hy' : y ∈ S' := Finset.mem_erase.2 ⟨hya, hxy.2.1⟩
    rw [hj₁ (hmem _ ⟨hxy.1, hxa⟩ ⟨hxy.2.1, hya⟩)]
    exact hfs x y ⟨hx', hy', hxy.2.2.1,
      hxy.2.2.2.imp (fun h c hc => h c (Finset.mem_of_mem_erase hc))
      fun h c hc => h c (Finset.mem_of_mem_erase hc)⟩ θ hθ

/-- **The sides fill the rim.**  The segments over the cyclic sides form the boundary of the
triangle. -/
theorem iUnion_fanSides {S : Finset ℝ} {a p o : ℝ} (ha : a ∈ S) (hp : p ∈ S) (ho : o ∈ S)
    (hap : a < p) (hpo : p < o) (hS : ∀ x ∈ S, a ≤ x ∧ (x ≤ p ∨ x = o)) :
    ⋃ x, ⋃ y, ⋃ (_ : IsCyclicSide S x y), segment ℝ (fanPoint x)
        (if y = o then (0 : Fin 2 → ℝ) else fanPoint y) =
      segment ℝ (fanPoint a) (fanPoint p) ∪ segment ℝ (fanPoint p) 0 ∪
        segment ℝ (fanPoint a) 0 := by
  classical
  have hne : ∀ x ∈ S, x ≠ o → x ≤ p := fun x hx h => (hS x hx).2.resolve_right h
  have hhigh : ∀ x ∈ S, x ≤ o := fun x hx =>
    (hS x hx).2.elim (fun h => h.trans hpo.le) le_of_eq
  refine Subset.antisymm (iUnion₂_subset fun x y => iUnion_subset fun h => ?_) ?_
  · by_cases hy : y = o
    · subst hy
      rw [if_pos rfl]
      rcases h.2.2.2 with h' | h'
      · obtain rfl : x = p := ((hne x h.1 h.2.2.1.ne).antisymm
          ((h' p hp).resolve_right hpo.not_ge))
        exact fun z hz => Or.inl (Or.inr hz)
      · obtain rfl : x = a := ((h' a ha).1).antisymm (hS x h.1).1
        exact fun z hz => Or.inr hz
    · rw [if_neg hy]
      intro z hz
      rw [segment_fanPoint h.2.2.1.le] at hz
      rw [segment_fanPoint hap.le]
      obtain ⟨c, hc, rfl⟩ := hz
      exact Or.inl (Or.inl ⟨c, ⟨(hS x h.1).1.trans hc.1, hc.2.trans (hne y h.2.1 hy)⟩, rfl⟩)
  · have hside : ∀ x y, IsCyclicSide S x y → segment ℝ (fanPoint x)
        (if y = o then (0 : Fin 2 → ℝ) else fanPoint y) ⊆ ⋃ x, ⋃ y, ⋃ (_ : IsCyclicSide S x y),
          segment ℝ (fanPoint x) (if y = o then (0 : Fin 2 → ℝ) else fanPoint y) := fun x y h =>
      (subset_iUnion₂ (s := fun y (_ : IsCyclicSide S x y) => segment ℝ (fanPoint x)
        (if y = o then (0 : Fin 2 → ℝ) else fanPoint y)) y h).trans
        (subset_iUnion (fun x => ⋃ y, ⋃ (_ : IsCyclicSide S x y), segment ℝ (fanPoint x)
          (if y = o then (0 : Fin 2 → ℝ) else fanPoint y)) x)
    refine union_subset (union_subset ?_ ?_) ?_
    · intro z hz
      rw [segment_fanPoint hap.le] at hz
      obtain ⟨c, hc, rfl⟩ := hz
      -- the last corner not above `c`, short of the second greatest
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.1 ((S.filter fun x => x ≤ c ∧ x < p).max'_mem
        ⟨a, Finset.mem_filter.2 ⟨ha, hc.1, hap⟩⟩)
      set x := (S.filter fun x => x ≤ c ∧ x < p).max' ⟨a, Finset.mem_filter.2 ⟨ha, hc.1, hap⟩⟩
      obtain ⟨y, hyp, hxy, hnext⟩ := exists_next hx₁ hp hx₂.2
      have hcy : c ≤ y := by
        rcases eq_or_lt_of_le hyp with e | hyp'
        · exact hc.2.trans e.ge
        · by_contra hlt
          exact hxy.2.2.1.not_ge (Finset.le_max' _ y
            (Finset.mem_filter.2 ⟨hxy.2.1, (not_le.1 hlt).le, hyp'⟩))
      refine hside x y hxy ?_
      rw [if_neg (hyp.trans_lt hpo).ne, segment_fanPoint hxy.2.2.1.le]
      exact ⟨c, ⟨hx₂.1, hcy⟩, rfl⟩
    · simpa using hside p o ⟨hp, ho, hpo, Or.inl fun x hx => (hS x hx).2.imp id fun h => h.ge⟩
    · simpa using hside a o ⟨ha, ho, hap.trans hpo, Or.inr fun x hx => ⟨(hS x hx).1, hhigh x hx⟩⟩

end LowDimensionalTopology.Tower

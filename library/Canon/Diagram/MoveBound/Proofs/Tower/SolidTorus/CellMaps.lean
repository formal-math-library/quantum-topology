/-
Maps of cells with boundedly many pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Straightened
import Canon.Other.Proofs.Lemmas.Manifold.PL.PolygonExtend

/-!
# Cell maps and the absorption of a triangle

A cell map is a continuous bijection of two sets with boundedly many pieces.  A parametrisation by
the model polygon with a vertex `q` between the first two extends over a triangle attached along
the two sides at `q` to one by the polygon without `q`, at the cost of a factor four.

## Main definitions

* `LowDimensionalTopology.Tower.IsCellMap`.

## Main results

* `LowDimensionalTopology.Tower.exists_cellMap_attach`.

Route: the construction of `Canon.exists_bijOn_attach`, with counts.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A continuous bijection of `X` onto `Y` with at most `K` pieces. -/
def IsCellMap (K : ℕ) (f : E → F) (X : Set E) (Y : Set F) : Prop :=
  HasPiecesOn K f X ∧ ContinuousOn f X ∧ BijOn f X Y

variable {K L : ℕ} {f : E → F} {g : F → G} {X X' : Set E} {Y Y' : Set F} {Z : Set G}

/-- More pieces may be allowed. -/
theorem IsCellMap.mono (h : IsCellMap K f X Y) (hKL : K ≤ L) : IsCellMap L f X Y :=
  ⟨h.1.mono hKL, h.2⟩

/-- An affine bijection is a cell map with one piece. -/
theorem isCellMap_affine (A : E →ᴬ[ℝ] F) (h : BijOn A X Y) : IsCellMap 1 A X Y :=
  ⟨hasPiecesOn_affine (A : E →ᵃ[ℝ] F) X, A.continuous.continuousOn, h⟩

/-- Cell maps compose. -/
theorem IsCellMap.comp (hg : IsCellMap L g Y Z) (hf : IsCellMap K f X Y) :
    IsCellMap (L * K) (g ∘ f) X Z :=
  ⟨hg.1.comp hf.1 hf.2.2.mapsTo, hg.2.1.comp hf.2.1 hf.2.2.mapsTo, hg.2.2.comp hf.2.2⟩

/-- Cell maps that agree where the sources meet glue, if the meeting of the targets comes from
that of the sources. -/
theorem IsCellMap.exists_union {f' : E → F} (hf : IsCellMap K f X Y) (hf' : IsCellMap L f' X' Y')
    (hX : IsClosed X) (hX' : IsClosed X') (hag : EqOn f f' (X ∩ X'))
    (hY : Y ∩ Y' ⊆ f '' (X ∩ X')) :
    ∃ j, IsCellMap (K + L) j (X ∪ X') (Y ∪ Y') ∧ EqOn j f X ∧ EqOn j f' X' := by
  obtain ⟨j, h₁, h₂, h₃, h₄, h₅⟩ := exists_glue_pair hX hX' hf.1 hf'.1 hf.2.1 hf'.2.1 hf.2.2
    hf'.2.2 hag (Subset.antisymm (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨hf.2.2.mapsTo hx.1, hag hx ▸ hf'.2.2.mapsTo hx.2⟩) hY)
  exact ⟨j, ⟨h₁, h₂, h₃⟩, h₄, h₅⟩

open Canon

/-- The map of the polygon less a central piece onto the polygon with one more vertex is affine
on the old polygon and on two triangles. -/
theorem exists_cellMap_insert {S : Set ℝ} {a q b o : ℝ} (hfin : S.Finite) (ha : a ∈ S) (hb : b ∈ S)
    (ho : o ∈ S) (haq : a < q) (hqb : q < b) (hbo : b < o)
    (hS : ∀ c ∈ S, c = a ∨ b ≤ c ∧ c ≤ o) :
    ∃ ψ, IsCellMap 3 ψ
        (modelPolygon (S \ {a}) ∪
          (modelPolygon {a, b, o} ∩ parabolaWeights a b o ⁻¹' (centralPiece 0 ∪ centralPiece 1)))
        (modelPolygon (insert q S)) ∧
      EqOn ψ id (modelPolygon (S \ {a})) ∧
      EqOn ψ (simplexMap ![parabolaVertex q, parabolaVertex b, parabolaVertex o] ∘
          centralStretch 0 ∘ parabolaWeights a b o)
        (modelPolygon {a, b, o} ∩ parabolaWeights a b o ⁻¹' centralPiece 0) ∧
      EqOn ψ (simplexMap ![parabolaVertex a, parabolaVertex q, parabolaVertex o] ∘
          centralStretch 1 ∘ parabolaWeights a b o)
        (modelPolygon {a, b, o} ∩ parabolaWeights a b o ⁻¹' centralPiece 1) := by
  obtain ⟨ψ, hψ, hR, h₀, h₁⟩ := exists_bijOn_modelPolygon_insert hfin ha hb ho haq hqb hbo hS
  refine ⟨ψ, ⟨?_, hψ.isPiecewiseAffineOn.1, hψ.bijOn⟩, hR, h₀, h₁⟩
  rw [preimage_union, inter_union_distrib_left]
  refine HasPiecesOn.union (K := 1) (L := 2) ?_ (HasPiecesOn.union (K := 1) (L := 1) ?_ ?_)
  · exact (hasPiecesOn_affine (AffineMap.id ℝ (Fin 2 → ℝ)) _).congr hR.symm
  · exact (hasPiecesOn_affine (((simplexMap _).comp ((centralStretch 0).comp
      (parabolaWeights a b o)) : (Fin 2 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ)) : (Fin 2 → ℝ) →ᵃ[ℝ] _) _).congr
        h₀.symm
  · exact (hasPiecesOn_affine (((simplexMap _).comp ((centralStretch 1).comp
      (parabolaWeights a b o)) : (Fin 2 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ)) : (Fin 2 → ℝ) →ᵃ[ℝ] _) _).congr
        h₁.symm

/-- **A triangle is absorbed.**  A parametrisation with `K` pieces by the polygon with the vertex
`q` gives one with `4 K` pieces of the union with a triangle attached along the two sides at `q`,
by the polygon without `q`. -/
theorem exists_cellMap_attach {S : Set ℝ} {a q b o : ℝ} (hfin : S.Finite) (ha : a ∈ S) (hb : b ∈ S)
    (ho : o ∈ S) (haq : a < q) (hqb : q < b) (hbo : b < o)
    (hS : ∀ c ∈ S, c = a ∨ b ≤ c ∧ c ≤ o) (hK : 1 ≤ K)
    {φ : (Fin 2 → ℝ) → E} (hφ : IsCellMap K φ (modelPolygon (insert q S)) X) {A B C : E}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hAC : ∀ θ ∈ Icc (0 : ℝ) 1, φ (AffineMap.lineMap (parabolaVertex a) (parabolaVertex q) θ) =
      AffineMap.lineMap A C θ)
    (hCB : ∀ θ ∈ Icc (0 : ℝ) 1, φ (AffineMap.lineMap (parabolaVertex q) (parabolaVertex b) θ) =
      AffineMap.lineMap C B θ)
    (hX : X ∩ convexHull ℝ (range ![A, B, C]) ⊆ segment ℝ A C ∪ segment ℝ C B) :
    ∃ j, IsCellMap (4 * K) j (modelPolygon S) (X ∪ convexHull ℝ (range ![A, B, C])) ∧
      EqOn j φ (modelPolygon (S \ {a})) ∧
      EqOn j φ (segment ℝ (parabolaVertex a) (parabolaVertex o)) ∧
      ∀ θ ∈ Icc (0 : ℝ) 1, j (AffineMap.lineMap (parabolaVertex a) (parabolaVertex b) θ) =
        AffineMap.lineMap A B θ := by
  have hab : a < b := haq.trans hqb
  have hao : a < o := hab.trans hbo
  obtain ⟨ψ, hψ, hψR, hψ₀, hψ₁⟩ := exists_cellMap_insert hfin ha hb ho haq hqb hbo hS
  let W := parabolaWeights a b o
  have hW := bijOn_parabolaWeights hab.ne hao.ne hbo.ne
  have hW' : modelPolygon {a, b, o} ⊆
      W ⁻¹' (centralPiece 0 ∪ centralPiece 1 ∪ centralPiece 2) := by
    intro z hz
    obtain ⟨k, -, hk⟩ := (Finset.univ : Finset (Fin 3)).exists_min_image (W z) Finset.univ_nonempty
    have : W z ∈ centralPiece k := ⟨hW.mapsTo hz, fun i => hk i (Finset.mem_univ i)⟩
    fin_cases k
    exacts [Or.inl (Or.inl this), Or.inl (Or.inr this), Or.inr this]
  have f₂ : IsCellMap 1 (simplexMap ![A, B, C] ∘ centralStretch 2 ∘ W)
      (modelPolygon {a, b, o} ∩ W ⁻¹' centralPiece 2) (convexHull ℝ (range ![A, B, C])) :=
    isCellMap_affine ((simplexMap ![A, B, C]).comp ((centralStretch 2).comp W))
      (((bijOn_simplexMap hABC).comp (bijOn_centralStretch 2)).comp
        ⟨fun z hz => hz.2, hW.injOn.mono inter_subset_left, fun w hw =>
          let ⟨z, hz, he⟩ := hW.surjOn hw.1
          ⟨z, ⟨hz, mem_preimage.2 (he.symm ▸ hw)⟩, he⟩⟩)
  -- the two halves of the broken side
  have hside : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ z ∈ modelPolygon {a, b, o},
      (W z = ![(θ / 3 + (1 - θ)), θ / 3, θ / 3] →
        W z ∈ centralPiece 1 ∧ φ (ψ z) = AffineMap.lineMap A C θ) ∧
      (W z = ![(1 - θ) / 3, ((1 - θ) / 3 + θ), (1 - θ) / 3] →
        W z ∈ centralPiece 0 ∧ φ (ψ z) = AffineMap.lineMap C B θ) := by
    refine fun θ hθ z hz => ⟨fun hw => ?_, fun hw => ?_⟩
    · have h₁ : W z ∈ centralPiece 1 := ⟨hW.mapsTo hz, fun i => by
        rw [hw]
        fin_cases i <;> simp <;> linarith [hθ.1, hθ.2]⟩
      refine ⟨h₁, ?_⟩
      rw [hψ₁ ⟨hz, h₁⟩, ← hAC θ hθ]
      congr 1
      show simplexMap _ (centralStretch 1 (W z)) = _
      rw [hw]
      funext i
      fin_cases i <;> simp [Fin.sum_univ_three, centralStretch_apply, parabolaVertex,
        AffineMap.lineMap_apply_module] <;> first | ring1 | (left; ring1)
    · have h₁ : W z ∈ centralPiece 0 := ⟨hW.mapsTo hz, fun i => by
        rw [hw]
        fin_cases i <;> simp <;> linarith [hθ.1, hθ.2]⟩
      refine ⟨h₁, ?_⟩
      rw [hψ₀ ⟨hz, h₁⟩, ← hCB θ hθ]
      congr 1
      show simplexMap _ (centralStretch 0 (W z)) = _
      rw [hw]
      funext i
      fin_cases i <;> simp [Fin.sum_univ_three, centralStretch_apply, parabolaVertex,
        AffineMap.lineMap_apply_module] <;> first | ring1 | (left; ring1)
  have hagree : EqOn (φ ∘ ψ) (simplexMap ![A, B, C] ∘ centralStretch 2 ∘ W)
      ((modelPolygon (S \ {a}) ∪
          (modelPolygon {a, b, o} ∩ W ⁻¹' (centralPiece 0 ∪ centralPiece 1))) ∩
        (modelPolygon {a, b, o} ∩ W ⁻¹' centralPiece 2)) := by
    rintro z ⟨hz, hzN, hz₂⟩
    have hz' : W z ∈ centralPiece 0 ∪ centralPiece 1 := by
      rcases hz with hzR | hzN'
      · refine Or.inl ⟨hW.mapsTo hzN, ?_⟩
        have hseg := (modelPolygon_first ha hb ho hab hbo hS).2 ⟨hzR, hzN⟩
        rw [segment_eq_image_lineMap] at hseg
        obtain ⟨s, -, rfl⟩ := hseg
        have h₀ : W (AffineMap.lineMap (parabolaVertex b) (parabolaVertex o) s) 0 = 0 := by
          have hw := parabolaWeights_lineMap hab.ne hao.ne hbo.ne 1 2 s
          simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
            Matrix.tail_cons, Matrix.head_cons] at hw
          show parabolaWeights a b o _ 0 = 0
          rw [hw]; simp [AffineMap.lineMap_apply_module]
        intro i
        exact h₀.le.trans ((hW.mapsTo hzN).1 i)
      · exact hzN'.2
    show φ (ψ z) = simplexMap ![A, B, C] (centralStretch 2 (W z))
    have hsum := (hW.mapsTo hzN).2
    rw [Fin.sum_univ_three] at hsum
    change W z 0 + W z 1 + W z 2 = 1 at hsum
    rcases hz' with h | h
    · have e : W z 0 = W z 2 := le_antisymm (h.2 2) (hz₂.2 0)
      rw [((hside (W z 1 - W z 2) ⟨by linarith [hz₂.2 1],
        by linarith [h.1.1 0, h.1.1 2]⟩ z hzN).2 (by
          funext i; fin_cases i <;> simp <;> linarith)).2]
      simp [Fin.sum_univ_three, centralStretch_apply, AffineMap.lineMap_apply_module, e]
      rw [add_comm]
      congr 2
      linarith
    · have e : W z 1 = W z 2 := le_antisymm (h.2 2) (hz₂.2 1)
      rw [((hside (3 * W z 2) ⟨by linarith [h.1.1 2], by linarith [h.2 0]⟩ z hzN).1 (by
          funext i; fin_cases i <;> simp <;> linarith)).2]
      simp [Fin.sum_univ_three, centralStretch_apply, AffineMap.lineMap_apply_module, e]
      congr 1
      linarith
  have hcl : ∀ s : Set (Fin 3 → ℝ), IsClosed s → IsClosed (modelPolygon {a, b, o} ∩ W ⁻¹' s) :=
    fun s hs => (isClosed_modelPolygon (Set.toFinite _)).inter (hs.preimage W.continuous)
  obtain ⟨j, hj, hj₁, hj₂⟩ := IsCellMap.exists_union (hφ.comp hψ) f₂
    ((isClosed_modelPolygon (hfin.subset fun _ h => h.1)).union
      (hcl _ ((isClosed_centralPiece 0).union (isClosed_centralPiece 1))))
    (hcl _ (isClosed_centralPiece 2)) hagree (by
      intro x hx
      rcases hX hx with hx' | hx' <;> rw [segment_eq_image_lineMap] at hx' <;>
        obtain ⟨θ, hθ, rfl⟩ := hx'
      · obtain ⟨z, hz, hzw⟩ := hW.surjOn
          (show ![(θ / 3 + (1 - θ)), θ / 3, θ / 3] ∈ stdSimplex ℝ (Fin 3) from
            ⟨fun i => by fin_cases i <;> simp <;> linarith [hθ.1, hθ.2],
              by simp [Fin.sum_univ_three]; ring⟩)
        obtain ⟨h₁, h₂⟩ := (hside θ hθ z hz).1 hzw
        refine ⟨z, ⟨Or.inr ⟨hz, Or.inr h₁⟩, hz, hW.mapsTo hz, fun i => ?_⟩, h₂⟩
        show parabolaWeights a b o z _ ≤ parabolaWeights a b o z i
        rw [hzw]
        fin_cases i <;> simp <;> linarith [hθ.1, hθ.2]
      · obtain ⟨z, hz, hzw⟩ := hW.surjOn
          (show ![(1 - θ) / 3, ((1 - θ) / 3 + θ), (1 - θ) / 3] ∈ stdSimplex ℝ (Fin 3) from
            ⟨fun i => by fin_cases i <;> simp <;> linarith [hθ.1, hθ.2],
              by simp [Fin.sum_univ_three]; ring⟩)
        obtain ⟨h₁, h₂⟩ := (hside θ hθ z hz).2 hzw
        refine ⟨z, ⟨Or.inr ⟨hz, Or.inl h₁⟩, hz, hW.mapsTo hz, fun i => ?_⟩, h₂⟩
        show parabolaWeights a b o z _ ≤ parabolaWeights a b o z i
        rw [hzw]
        fin_cases i <;> simp <;> linarith [hθ.1, hθ.2])
  have hcover : modelPolygon (S \ {a}) ∪
        (modelPolygon {a, b, o} ∩ W ⁻¹' (centralPiece 0 ∪ centralPiece 1)) ∪
        (modelPolygon {a, b, o} ∩ W ⁻¹' centralPiece 2) = modelPolygon S := by
    rw [(modelPolygon_first ha hb ho hab hbo hS).1, union_assoc, ← inter_union_distrib_left,
      ← preimage_union]
    congr 1
    exact inter_eq_left.2 hW'
  rw [hcover] at hj
  refine ⟨j, hj.mono (by omega), fun z hz => ?_, fun z hz => ?_, fun θ hθ => ?_⟩
  · exact (hj₁ (Or.inl hz)).trans (congrArg φ (hψR hz))
  · have hzN : z ∈ modelPolygon {a, b, o} := by
      rw [← modelPolygon_pair] at hz; exact modelPolygon_mono (by simp [insert_subset_iff]) hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    have hw := parabolaWeights_lineMap hab.ne hao.ne hbo.ne 0 2 s
    simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons] at hw
    have h₁ : W (AffineMap.lineMap (parabolaVertex a) (parabolaVertex o) s) ∈ centralPiece 1 :=
      ⟨hW.mapsTo hzN, fun i => by
        show parabolaWeights a b o _ _ ≤ parabolaWeights a b o _ i
        rw [hw]
        fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> linarith [hs.1, hs.2]⟩
    refine (hj₁ (Or.inr ⟨hzN, Or.inr h₁⟩)).trans ?_
    show φ (ψ _) = _
    rw [hψ₁ ⟨hzN, h₁⟩]
    congr 1
    show simplexMap _ (centralStretch 1 (parabolaWeights a b o _)) = _
    rw [hw]
    funext i
    fin_cases i <;> simp [Fin.sum_univ_three, centralStretch_apply, parabolaVertex,
      AffineMap.lineMap_apply_module]
  · have hzN : AffineMap.lineMap (parabolaVertex a) (parabolaVertex b) θ ∈
        modelPolygon {a, b, o} :=
      modelPolygon_mono (S := {a, b}) (by simp [insert_subset_iff])
        (by rw [modelPolygon_pair, segment_eq_image_lineMap]; exact ⟨θ, hθ, rfl⟩)
    have hw := parabolaWeights_lineMap hab.ne hao.ne hbo.ne 0 1 θ
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hw
    have h₂ : W (AffineMap.lineMap (parabolaVertex a) (parabolaVertex b) θ) ∈ centralPiece 2 :=
      ⟨hW.mapsTo hzN, fun i => by
        show parabolaWeights a b o _ _ ≤ parabolaWeights a b o _ i
        rw [hw]
        fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> linarith [hθ.1, hθ.2]⟩
    refine (hj₂ ⟨hzN, h₂⟩).trans ?_
    show simplexMap _ (centralStretch 2 (parabolaWeights a b o _)) = _
    rw [hw]
    simp [Fin.sum_univ_three, centralStretch_apply, AffineMap.lineMap_apply_module]

end LowDimensionalTopology.Tower

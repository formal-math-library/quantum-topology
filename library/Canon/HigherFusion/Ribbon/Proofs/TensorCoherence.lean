import Canon.HigherFusion.Ribbon.Proofs.MovedSlides
import Canon.HigherFusion.Ribbon.Proofs.TensorClasses

/-!
# The associator of the tensor product of words at vertices

At a vertex of the level `3` of the first direction two points, one in each inner interval, cut
out three small frames for the edges.  The straightenings in these are carried into frames split
at either point, where both bracketings give the same straightening moved along the frame.

## Main results

* `HigherFusion.Ribbon.columnTensor_associatorAt`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

/-- The moving points of a changed straightening. -/
theorem Straightening.moved_point {m : ℕ} {P : PointConfig m} (S : Straightening P) {a r : ℝ}
    (hr : 0 < r) (hS : ∀ i q, a + r * (S.moves.point i q).1 ∈ Ioo (0 : ℝ) 1) (i : Fin m)
    (q : ℝ × ℝ) :
    (S.moved hr hS).moves.point i q = (a + r * (S.moves.point i q).1, (S.moves.point i q).2) ∧
      (S.moved hr hS).moves.frame i q = (r * (S.moves.frame i q).1, (S.moves.frame i q).2) := by
  simp [moved, movedMoves, EndMoves.slid, slidePoint_one, slideSpread]

/-- A configuration in a frame with the same sides on an equal simplex. -/
theorem HasFrameConfig.transport {k : Fin 3 → ℕ} {l : ℕ} {y z : OrientedTangSimplex k l}
    (e : y = z) {F : BoxFrame y.I} {G : BoxFrame z.I}
    (hFG : G.left = F.left ∧ G.width = F.width) {p : ExtSimplex l} {i : Fin (k 2 + 1)} {m : ℕ}
    {P : PointConfig m} (h : HasFrameConfig y F p i P) : HasFrameConfig z G p i P := by
  subst e
  obtain rfl := BoxFrame.ext_sides hFG.1 hFG.2
  exact h

section Vertex

variable {a b : SimplexCategory} {y : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0}

/-- A slide followed by one that carries the straightening. -/
theorem StandardSlide.comp_moved {G G' : BoxFrame y.I} {m n : ℕ} {P : PointConfig m}
    {Q : PointConfig n} {S : Straightening P} {T : Straightening Q} {f : endWord y ⟶ wordObj S}
    (hf : StandardSlide y G S f) {c r : ℝ} (hT : S.IsMovedBy T c r)
    (hleft : G.left 0 (ExtSimplex.vertex 0) =
      G'.left 0 (ExtSimplex.vertex 0) + c * G'.width 0 (ExtSimplex.vertex 0))
    (hwidth : G.width 0 (ExtSimplex.vertex 0) = r * G'.width 0 (ExtSimplex.vertex 0))
    (hone : G.left 1 (ExtSimplex.vertex 0) = G'.left 1 (ExtSimplex.vertex 0) ∧
      G.width 1 (ExtSimplex.vertex 0) = G'.width 1 (ExtSimplex.vertex 0)) :
    StandardSlide y G' T (f ≫ eqToHom (show wordObj S = wordObj T from hT.word_eq.symm)) := by
  obtain ⟨g, hg, hg'⟩ := hT.exists_slidesFrame (SlidesFrame.hasConfig hf).2 hleft hwidth hone
  obtain rfl : g = eqToHom (show wordObj S = wordObj T from hT.word_eq.symm) :=
    eq_eqToHom_of_heq_strands (X := wordObj S) (Y := wordObj T) _ hg'
  exact SlidesFrame.comp hf hg

end Vertex

/-- The coherence of two bracketings from slides whose targets agree. -/
theorem associator_of_slides {C : Type} [SmallCategory C] [MonoidalCategory C]
    {x y z xy yz xyz A B B₀ B₁ D T₃ U T₀ U' T₁ T₂ : C} {ψ₃ : x ⊗ y ⟶ xy} {ψ₁ : xy ⊗ z ⟶ xyz}
    {ψ₀ : y ⊗ z ⟶ yz} {ψ₂ : x ⊗ yz ⟶ xyz} {f : x ⟶ A} {g : y ⟶ B} {k : z ⟶ D}
    {t₃ : xy ⟶ T₃} {t₀ : yz ⟶ T₀} {t₁ : xyz ≅ T₁} (eB₀ : B = B₀) (eB₁ : B = B₁)
    (e₃ : T₃ = A ⊗ B₀) (eU : T₃ = U) (e₀ : T₀ = B₁ ⊗ D) (eU' : T₀ = U') (e₁ : T₁ = U ⊗ D)
    (e₂ : T₂ = A ⊗ U') (e : T₁ = T₂)
    (hα : ∀ h : (A ⊗ B) ⊗ D = A ⊗ (B ⊗ D), (α_ A B D).hom = eqToHom h)
    (h₃ : f ⊗ₘ (g ≫ eqToHom eB₀) = ψ₃ ≫ t₃ ≫ eqToHom e₃)
    (h₁ : (t₃ ≫ eqToHom eU) ⊗ₘ k = ψ₁ ≫ t₁.hom ≫ eqToHom e₁)
    (h₀ : (g ≫ eqToHom eB₁) ⊗ₘ k = ψ₀ ≫ t₀ ≫ eqToHom e₀)
    (h₂ : f ⊗ₘ (t₀ ≫ eqToHom eU') = ψ₂ ≫ (t₁.hom ≫ eqToHom e) ≫ eqToHom e₂) :
    (α_ x y z).hom ≫ (x ◁ ψ₀) ≫ ψ₂ = (ψ₃ ▷ z) ≫ ψ₁ := by
  subst eB₀ eB₁ eU eU' e₃ e₀ e₁ e₂
  simp only [eqToHom_refl, Category.comp_id] at h₀ h₁ h₂ h₃
  rw [← hα e] at h₂
  refine (cancel_mono (t₁.hom ≫ (α_ A B D).hom)).1 ?_
  rw [Category.assoc, Category.assoc, ← h₂, whiskerLeft_comp_tensorHom, ← h₀,
    ← associator_naturality, h₃, Category.assoc, ← reassoc_of% h₁,
    whiskerRight_comp_tensorHom_assoc]

/-- Two positive quotients with a common denominator below one. -/
theorem mem_Ioo_div {u v : ℝ} (h0 : 0 < u) (h1 : u < v) : u / v ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos h0 (h0.trans h1), (div_lt_one (h0.trans h1)).2 h1⟩

/-- The bracketings of three straightenings in the frames split at either point. -/
theorem isMovedBy_rebracket {m₁ m₂ m₃ : ℕ} {P₁ : PointConfig m₁} {P₂ : PointConfig m₂}
    {P₃ : PointConfig m₃} {Q₂ : PointConfig m₂} {R : PointConfig (m₁ + m₂)}
    {R' : PointConfig (m₂ + m₃)} {S₁ : Straightening P₁} {S₂ : Straightening P₂}
    {S₂' : Straightening Q₂} {S₃ : Straightening P₃} {U : Straightening R}
    {U' : Straightening R'} {d : ℝ}
    (hU : ((S₁.juxtapose S₂).rescale (c := 1 / 2) one_half_pos).IsMovedBy U (-d) 2)
    (hU' : ((S₂'.juxtapose S₃).rescale (c := 1 / 2) one_half_pos).IsMovedBy U' (d - 1) 2)
    (hS : ∀ i s, (S₂'.moves.point i (s, 0)).1 = 1 - d + (S₂.moves.point i (s, 0)).1 ∧
      (S₂'.moves.point i (s, 0)).2 = (S₂.moves.point i (s, 0)).2 ∧
      S₂'.moves.frame i (s, 0) = S₂.moves.frame i (s, 0) ∧ Q₂.speed i = P₂.speed i) :
    ((U.juxtapose S₃).rescale (c := 1 / 2) one_half_pos).IsMovedBy
      ((S₁.juxtapose U').rescale (c := 1 / 2) one_half_pos) (d / 2) 1 := by
  refine ⟨one_pos, Nat.add_assoc _ _ _, fun i s => ?_, fun i => ?_⟩
  all_goals
    induction i using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left k =>
        rw [show Fin.cast (Nat.add_assoc m₁ m₂ m₃) (Fin.castAdd m₃ (Fin.castAdd m₂ k)) =
          Fin.castAdd (m₂ + m₃) k from rfl]
        have hm := hU.moves (Fin.castAdd m₂ k)
        have hv := hU.speed (Fin.castAdd m₂ k)
        simp [Straightening.rescale, Straightening.juxtapose, EndMoves.juxtapose,
          PointConfig.rescale, PointConfig.juxtapose, halfPoint] at hm hv ⊢
        simp [hm, hv]
        all_goals exact ⟨by ring, by ring⟩
      | right k =>
        rw [show Fin.cast (Nat.add_assoc m₁ m₂ m₃) (Fin.castAdd m₃ (Fin.natAdd m₁ k)) =
          Fin.natAdd m₁ (Fin.castAdd m₃ k) from rfl]
        have hm := hU.moves (Fin.natAdd m₁ k)
        have hv := hU.speed (Fin.natAdd m₁ k)
        have hm' := hU'.moves (Fin.castAdd m₃ k)
        have hv' := hU'.speed (Fin.castAdd m₃ k)
        simp [Straightening.rescale, Straightening.juxtapose, EndMoves.juxtapose,
          PointConfig.rescale, PointConfig.juxtapose, halfPoint] at hm hv hm' hv' ⊢
        simp [hm, hv, hm', hv', fun t => (hS k t).1, fun t => (hS k t).2.1,
          fun t => (hS k t).2.2.1, (hS k 0).2.2.2]
        try ring_nf
    | right k =>
      rw [show Fin.cast (Nat.add_assoc m₁ m₂ m₃) (Fin.natAdd (m₁ + m₂) k) =
        Fin.natAdd m₁ (Fin.natAdd m₂ k) from Fin.ext (Nat.add_assoc _ _ _)]
      have hm' := hU'.moves (Fin.natAdd m₂ k)
      have hv' := hU'.speed (Fin.natAdd m₂ k)
      simp [Straightening.rescale, Straightening.juxtapose, EndMoves.juxtapose,
        PointConfig.rescale, PointConfig.juxtapose, halfPoint] at hm' hv' ⊢
      simp [hm', hv']
      all_goals exact ⟨by ring, by ring⟩

/-- A quarter into the first and a quarter before the end of the second inner interval lie two
points in order, which give small frames and split frames at a vertex of the level `3`. -/
theorem exists_cuts (J : IntSimplex 3 0) :
    ∃ (c₁ c₂ W : ExtSimplex 0 → ℝ), ExtSimplex.IsSmooth c₁ ∧ ExtSimplex.IsSmooth c₂ ∧
      ExtSimplex.IsSmooth W ∧ ∀ p, 0 < W p ∧ c₁ p < c₂ p ∧ c₂ p - c₁ p < W p ∧
        c₁ p ∈ Icc (J.a 1 p) (J.b 1 p) ∧ c₂ p ∈ Icc (J.a 2 p) (J.b 2 p) ∧
        c₂ p - W p ≤ J.b 0 p ∧ J.a 3 p ≤ c₁ p + W p := by
  refine ⟨fun p => J.a 1 p + (J.b 1 p - J.a 1 p) * (1 / 4),
    fun p => J.b 2 p - (J.b 2 p - J.a 2 p) * (1 / 4), fun p => J.b (Fin.last 3) p - J.a 0 p,
    (J.smooth_a 1).add (((J.smooth_b 1).sub (J.smooth_a 1)).mul (ExtSimplex.isSmooth_const _)),
    (J.smooth_b 2).sub (((J.smooth_b 2).sub (J.smooth_a 2)).mul (ExtSimplex.isSmooth_const _)),
    (J.smooth_b _).sub (J.smooth_a 0), fun p => ?_⟩
  have h1 := J.lt 1 p
  have h2 := J.lt 2 p
  have h0 := J.lt 0 p
  have h3 := J.lt 3 p
  have a01 := J.a_mono 0 1 (by decide) p
  have a12 := J.a_mono 1 2 (by decide) p
  have b12 := J.b_mono 1 2 (by decide) p
  have b23 := J.b_mono 2 3 (by decide) p
  have e : (Fin.last 3 : Fin 4) = 3 := rfl
  simp only [mem_Icc, e]
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **The tensor product of words is associative at every vertex.** -/
theorem columnTensor_associatorAt
    (x : OrientedTangSimplex (columnLevel ⦋3⦌ ⦋1⦌ ⦋0⦌) 0) : columnTensor.AssociatorAt x := by
  let J : IntSimplex 3 0 := x.I 0
  obtain ⟨c₁, c₂, W, hc₁, hc₂, hW, hcut⟩ := exists_cuts J
  have hV : ExtSimplex.IsSmooth fun p => 3 * W p := (ExtSimplex.isSmooth_const 3).mul hW
  -- the four faces and their edges
  let face : Fin 4 → OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ ⦋0⦌) 0 := fun i =>
    vertexMap (P := tensorLevels ⦋1⦌) (faceOp i) x
  have h₃ : IsSplitAt ((face 3).I 0) c₁ fun p => 3 * W p :=
    ⟨hc₁, hV, fun p => by linarith [(hcut p).1], fun p => (hcut p).2.2.2.1, fun p => by
      show c₁ p - 3 * W p ≤ J.b 0 p
      obtain ⟨w, lt, -, -, -, l, -⟩ := hcut p
      linarith, fun p => by
      show J.a 2 p ≤ c₁ p + 3 * W p
      obtain ⟨w, -, -, -, -, -, g⟩ := hcut p
      linarith [J.a_mono 2 3 (by decide) p]⟩
  have h₀ : IsSplitAt ((face 0).I 0) c₂ fun p => 3 * W p :=
    ⟨hc₂, hV, fun p => by linarith [(hcut p).1], fun p => (hcut p).2.2.2.2.1, fun p => by
      show c₂ p - 3 * W p ≤ J.b 1 p
      obtain ⟨w, -, -, -, -, l, -⟩ := hcut p
      linarith [J.b_mono 0 1 (by decide) p], fun p => by
      show J.a 3 p ≤ c₂ p + 3 * W p
      obtain ⟨w, lt, -, -, -, -, g⟩ := hcut p
      linarith⟩
  have h₂ : IsSplitAt ((face 2).I 0) c₁ fun p => 3 * W p :=
    ⟨hc₁, hV, fun p => by linarith [(hcut p).1], fun p => (hcut p).2.2.2.1, fun p => by
      show c₁ p - 3 * W p ≤ J.b 0 p
      obtain ⟨w, lt, -, -, -, l, -⟩ := hcut p
      linarith, fun p => by
      show J.a 3 p ≤ c₁ p + 3 * W p
      obtain ⟨w, -, -, -, -, -, g⟩ := hcut p
      linarith⟩
  have h₁ : IsSplitAt ((face 1).I 0) c₂ fun p => 3 * W p :=
    ⟨hc₂, hV, fun p => by linarith [(hcut p).1], fun p => (hcut p).2.2.2.2.1, fun p => by
      show c₂ p - 3 * W p ≤ J.b 0 p
      obtain ⟨w, -, -, -, -, l, -⟩ := hcut p
      linarith, fun p => by
      show J.a 3 p ≤ c₂ p + 3 * W p
      obtain ⟨w, lt, -, -, -, -, g⟩ := hcut p
      linarith⟩
  -- the small frames
  have sA : IsSpan ((tensorFace 2 (face 3)).I 0) (c₁ - W) c₁ :=
    ⟨hc₁.sub hW, hc₁, fun p => by simp only [Pi.sub_apply]; linarith [(hcut p).1], fun p => by
      show c₁ p - W p ≤ J.b 0 p
      obtain ⟨-, lt, -, -, -, l, -⟩ := hcut p
      linarith, fun p => (hcut p).2.2.2.1.1⟩
  have sB : IsSpan ((tensorFace 0 (face 3)).I 0) c₁ c₂ :=
    ⟨hc₁, hc₂, fun p => (hcut p).2.1, fun p => (hcut p).2.2.2.1.2,
      fun p => (hcut p).2.2.2.2.1.1⟩
  have sC : IsSpan ((tensorFace 0 (face 1)).I 0) c₂ (c₂ + W) :=
    ⟨hc₂, hc₂.add hW, fun p => by simp only [Pi.add_apply]; linarith [(hcut p).1],
      fun p => (hcut p).2.2.2.2.1.2, fun p => by
      show J.a 3 p ≤ c₂ p + W p
      obtain ⟨-, lt, -, -, -, -, g⟩ := hcut p
      linarith⟩
  obtain ⟨mA, PA, SA, hPA⟩ := exists_straightened _ (spanFrame sA)
  obtain ⟨mB, PB, SB, hPB⟩ := exists_straightened _ (spanFrame sB)
  obtain ⟨mC, PC, SC, hPC⟩ := exists_straightened _ (spanFrame sC)
  obtain ⟨φA, hφA⟩ := exists_standardSlide _ hPA SA
  obtain ⟨φB, hφB⟩ := exists_standardSlide _ hPB SB
  obtain ⟨φC, hφC⟩ := exists_standardSlide _ hPC SC
  -- the numbers at the point
  set p : ExtSimplex 0 := ExtSimplex.vertex 0
  obtain ⟨w, lt, near, -, -, -, -⟩ := hcut p
  have hv : (0 : ℝ) < 3 * W p := by linarith
  set V := 3 * W p
  set δ := c₂ p - c₁ p with hδdef
  have hδ : 0 < δ := sub_pos.2 lt
  have hrA : 0 < W p / V := div_pos w hv
  have hrB : 0 < δ / V := div_pos hδ hv
  -- carried into the halves
  have mA' : ∀ i q,
      (V - W p) / V + W p / V * (SA.moves.point i q).1 ∈ Ioo (0 : ℝ) 1 := fun i q => by
    obtain ⟨s0, s1⟩ := (SA.moves.point_mem i q).1
    rw [div_mul_eq_mul_div, ← add_div]
    refine mem_Ioo_div ?_ ?_ <;> nlinarith
  have mB₃ : ∀ i q, 0 + δ / V * (SB.moves.point i q).1 ∈ Ioo (0 : ℝ) 1 := fun i q => by
    obtain ⟨s0, s1⟩ := (SB.moves.point_mem i q).1
    rw [div_mul_eq_mul_div, zero_add]
    refine mem_Ioo_div ?_ ?_ <;> nlinarith
  have mB₀ : ∀ i q, (V - δ) / V + δ / V * (SB.moves.point i q).1 ∈ Ioo (0 : ℝ) 1 := fun i q => by
    obtain ⟨s0, s1⟩ := (SB.moves.point_mem i q).1
    rw [div_mul_eq_mul_div, ← add_div]
    refine mem_Ioo_div ?_ ?_ <;> nlinarith
  have mC' : ∀ i q, 0 + W p / V * (SC.moves.point i q).1 ∈ Ioo (0 : ℝ) 1 := fun i q => by
    obtain ⟨s0, s1⟩ := (SC.moves.point_mem i q).1
    rw [div_mul_eq_mul_div, zero_add]
    refine mem_Ioo_div ?_ ?_ <;> nlinarith
  set SA' := SA.moved hrA mA'
  set SB₃ := SB.moved hrB mB₃
  set SB₀ := SB.moved hrB mB₀
  set SC' := SC.moved hrA mC'
  have wne : W (ExtSimplex.vertex 0) ≠ 0 := w.ne'
  have hA3 := StandardSlide.comp_moved hφA (G' := h₃.leftHalf) (SA.isMovedBy_moved hrA mA')
    (by simp [spanFrame, V, p]; field_simp [wne]; ring)
    (by simp [spanFrame, V, p]; field_simp [wne]) ⟨rfl, rfl⟩
  have hB3 := StandardSlide.comp_moved hφB (G' := h₃.rightHalf) (SB.isMovedBy_moved hrB mB₃)
    (by simp [spanFrame]) (by simp [spanFrame, V, δ, p]; field_simp [wne]) ⟨rfl, rfl⟩
  have hC1 := StandardSlide.comp_moved hφC (G' := h₁.rightHalf) (SC.isMovedBy_moved hrA mC')
    (by simp [spanFrame]) (by simp [spanFrame, V, p]; field_simp [wne]) ⟨rfl, rfl⟩
  have spanB₀ : IsSpan ((tensorFace 0 (face 3)).I 0) (c₂ - fun p => 3 * W p) c₂ :=
    ⟨hc₂.sub hV, hc₂, h₀.spanLeft.lt, h₀.spanLeft.le, h₀.spanLeft.ge⟩
  have hB0 := StandardSlide.comp_moved hφB (G' := spanFrame spanB₀) (SB.isMovedBy_moved hrB mB₀)
    (by simp [spanFrame, V, δ, p]; field_simp [wne]; ring)
    (by simp [spanFrame, V, δ, p]; field_simp [wne])
    ⟨rfl, rfl⟩
  set T₃ := (SA'.juxtapose SB₃).rescale (c := 1 / 2) one_half_pos
  obtain ⟨t₃, ht₃⟩ := exists_standardSlide _
    (h₃.hasFrameConfig (SlidesFrame.hasConfig hA3).2 (SlidesFrame.hasConfig hB3).2) T₃
  have mU : ∀ i q, -(δ / V) + 2 * (T₃.moves.point i q).1 ∈ Ioo (0 : ℝ) 1 := fun i q => by
    induction i using Fin.addCases with
    | left i =>
      simp [T₃, SA', Straightening.rescale, Straightening.juxtapose, EndMoves.juxtapose,
        halfPoint, Straightening.moved_point]
      obtain ⟨s0, s1⟩ := (SA.moves.point_mem i q).1
      constructor <;> field_simp <;> nlinarith
    | right i =>
      simp [T₃, SB₃, Straightening.rescale, Straightening.juxtapose, EndMoves.juxtapose,
        halfPoint, Straightening.moved_point]
      obtain ⟨s0, s1⟩ := (SB.moves.point_mem i q).1
      constructor <;> field_simp <;> nlinarith
  have spanU : IsSpan ((tensorFace 1 (face 3)).I 0) (c₂ - fun p => 3 * W p) c₂ :=
    ⟨hc₂.sub hV, hc₂, h₁.spanLeft.lt, h₁.spanLeft.le, h₁.spanLeft.ge⟩
  have hU := StandardSlide.comp_moved ht₃ (G' := spanFrame spanU) (T₃.isMovedBy_moved two_pos mU)
    (by simp [spanFrame, IsSplitAt.long, IsSplitAt.whole, BoxFrame.reindex, hδdef]
        field_simp; ring)
    (by simp [spanFrame, IsSplitAt.long, IsSplitAt.whole, BoxFrame.reindex]; ring) ⟨rfl, rfl⟩
  -- the outer edges
  have e23 : vertexMap (P := tensorLevels ⦋1⦌) (faceOp 0) (face 0) =
      vertexMap (P := tensorLevels ⦋1⦌) (faceOp 0) (face 1) :=
    vertexMap_vertexMap (P := tensorLevels ⦋1⦌) (by decide) x
  have e12 : vertexMap (P := tensorLevels ⦋1⦌) (faceOp 2) (face 0) =
      vertexMap (P := tensorLevels ⦋1⦌) (faceOp 0) (face 3) :=
    vertexMap_vertexMap (P := tensorLevels ⦋1⦌) (by decide) x
  have e13 : vertexMap (P := tensorLevels ⦋1⦌) (faceOp 1) (face 0) =
      vertexMap (P := tensorLevels ⦋1⦌) (faceOp 0) (face 2) :=
    vertexMap_vertexMap (P := tensorLevels ⦋1⦌) (by decide) x
  have e02 : vertexMap (P := tensorLevels ⦋1⦌) (faceOp 2) (face 1) =
      vertexMap (P := tensorLevels ⦋1⦌) (faceOp 1) (face 3) :=
    vertexMap_vertexMap (P := tensorLevels ⦋1⦌) (by decide) x
  have e03 : vertexMap (P := tensorLevels ⦋1⦌) (faceOp 1) (face 1) =
      vertexMap (P := tensorLevels ⦋1⦌) (faceOp 1) (face 2) :=
    vertexMap_vertexMap (P := tensorLevels ⦋1⦌) (by decide) x
  have e01 : vertexMap (P := tensorLevels ⦋1⦌) (faceOp 2) (face 2) =
      vertexMap (P := tensorLevels ⦋1⦌) (faceOp 2) (face 3) :=
    vertexMap_vertexMap (P := tensorLevels ⦋1⦌) (by decide) x
  -- the right and the whole bracket
  have spanT₀ : IsSpan ((tensorFace 0 (face 2)).I 0) (c₂ - fun p => 3 * W p)
      (c₂ + fun p => 3 * W p) :=
    ⟨hc₂.sub hV, hc₂.add hV, fun p => by
      simp only [Pi.sub_apply, Pi.add_apply]; linarith [(hcut p).1],
      h₀.spanLeft.le, h₀.spanRight.ge⟩
  have fA₀ : (spanFrame spanB₀).left = h₀.leftHalf.left ∧
      (spanFrame spanB₀).width = h₀.leftHalf.width := by
    constructor <;> funext j q <;> fin_cases j <;> rfl
  have fB₀ : h₁.rightHalf.left = h₀.rightHalf.left ∧
      h₁.rightHalf.width = h₀.rightHalf.width := by
    constructor <;> funext j q <;> fin_cases j <;> rfl
  have fC₀ : (spanFrame spanT₀).left = h₀.long.left ∧
      (spanFrame spanT₀).width = h₀.long.width := by
    constructor <;> funext j q <;> fin_cases j <;> rfl
  set T₀ := (SB₀.juxtapose SC').rescale (c := 1 / 2) one_half_pos
  obtain ⟨t₀, ht₀⟩ := exists_standardSlide _ ((h₀.hasFrameConfig
    ((SlidesFrame.hasConfig hB0).2.transport e12.symm ⟨fA₀.1.symm, fA₀.2.symm⟩)
    ((SlidesFrame.hasConfig hC1).2.transport e23.symm ⟨fB₀.1.symm, fB₀.2.symm⟩)).transport
      e13 (G := spanFrame spanT₀) fC₀) T₀
  have mU' : ∀ i q, δ / V - 1 + 2 * (T₀.moves.point i q).1 ∈ Ioo (0 : ℝ) 1 := fun i q => by
    induction i using Fin.addCases with
    | left i =>
      simp [T₀, SB₀, Straightening.rescale, Straightening.juxtapose, EndMoves.juxtapose,
        halfPoint, Straightening.moved_point]
      obtain ⟨s0, s1⟩ := (SB.moves.point_mem i q).1
      constructor <;> field_simp <;> nlinarith
    | right i =>
      simp [T₀, SC', Straightening.rescale, Straightening.juxtapose, EndMoves.juxtapose,
        halfPoint, Straightening.moved_point]
      obtain ⟨s0, s1⟩ := (SC.moves.point_mem i q).1
      constructor <;> field_simp <;> nlinarith
  have hU' := StandardSlide.comp_moved ht₀ (G' := h₂.rightHalf) (T₀.isMovedBy_moved two_pos mU')
    (by simp [spanFrame, V, δ, p]; field_simp [wne]; ring) (by simp [spanFrame]; ring)
    ⟨rfl, rfl⟩
  set U := T₃.moved two_pos mU
  set U' := T₀.moved two_pos mU'
  have fA₁ : (spanFrame spanU).left = h₁.leftHalf.left ∧
      (spanFrame spanU).width = h₁.leftHalf.width := by
    constructor <;> funext j q <;> fin_cases j <;> rfl
  have spanT₁ : IsSpan ((tensorFace 1 (face 2)).I 0) (c₂ - fun p => 3 * W p)
      (c₂ + fun p => 3 * W p) :=
    ⟨hc₂.sub hV, hc₂.add hV, fun p => by
      simp only [Pi.sub_apply, Pi.add_apply]; linarith [(hcut p).1],
      h₁.spanLeft.le, h₁.spanRight.ge⟩
  have fC₁ : (spanFrame spanT₁).left = h₁.long.left ∧
      (spanFrame spanT₁).width = h₁.long.width := by
    constructor <;> funext j q <;> fin_cases j <;> rfl
  set T₁ := (U.juxtapose SC').rescale (c := 1 / 2) one_half_pos
  obtain ⟨t₁, ht₁⟩ := exists_standardSlide _ ((h₁.hasFrameConfig
    ((SlidesFrame.hasConfig hU).2.transport e02.symm ⟨fA₁.1.symm, fA₁.2.symm⟩)
    (SlidesFrame.hasConfig hC1).2).transport e03 (G := spanFrame spanT₁) fC₁) T₁
  have hT : T₁.IsMovedBy ((SA'.juxtapose U').rescale (c := 1 / 2) one_half_pos) (δ / V / 2) 1 :=
    isMovedBy_rebracket (S₂ := SB₃) (S₂' := SB₀) (T₃.isMovedBy_moved two_pos mU)
      (T₀.isMovedBy_moved two_pos mU') fun i s =>
      ⟨by simp [SB₃, SB₀, Straightening.moved_point]; field_simp,
        by simp [SB₃, SB₀, Straightening.moved_point],
        by simp [SB₃, SB₀, Straightening.moved_point],
        ((SB.isMovedBy_moved hrB mB₀).speed i).trans ((SB.isMovedBy_moved hrB mB₃).speed i).symm⟩
  have ht₂ := StandardSlide.comp_moved ht₁ (G' := h₂.long) hT
    (by simp [spanFrame, IsSplitAt.long, IsSplitAt.whole, BoxFrame.reindex, V, δ, p]
        field_simp [wne]; ring)
    (by simp [spanFrame, IsSplitAt.long, IsSplitAt.whole, BoxFrame.reindex]) ⟨rfl, rfl⟩
  -- the four faces
  have q₃ := columnTensor_at (face 3) rfl rfl rfl h₃ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hA3 hB3 ht₃
  have q₁ := columnTensor_at (face 1) e02 rfl e03 h₁ fA₁ ⟨rfl, rfl⟩ fC₁ hU hC1 ht₁
  have q₀ := columnTensor_at (face 0) e12 e23 e13 h₀ fA₀ fB₀ fC₀ hB0 hC1 ht₀
  have q₂ := columnTensor_at (face 2) e01 rfl rfl h₂ (A := h₃.leftHalf)
    (by constructor <;> funext j q <;> fin_cases j <;> rfl) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hA3 hU' ht₂
  exact associator_of_slides _ _ _ _ _ _ _ _ _ (fun _ => rfl) q₃ q₁ q₀ q₂

end HigherFusion.Ribbon

end

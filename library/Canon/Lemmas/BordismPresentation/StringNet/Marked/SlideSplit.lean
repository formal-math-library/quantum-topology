import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopWindows

/-!
# Two parallel strands below a marked point resolved

Below the centre of a disc a strand and the lower side of a loop round the centre are parallel
strands. For local functions they are the sum, over simple colours and dual bases, of two vertices
at the lower corners of the loop, joined by its lower side.

## Main results

* `BordismPresentation.StringNets.IsLocalIn.exists_lowerSplits`: the resolution.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set TensorCat TensorNetwork StateSum
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe w s v u

/-- The part of the square below the height `1/2 - β/2`. -/
abbrev lowerBox (β : ℝ) : Set ℂ :=
  Icc 0 1 ×ℂ Icc 0 (1 / 2 - β / 2)

/-- The legs of the lower half of a loop coloured `i` round the centre, with the half-width `α`, and
of a strand with the letter `a` below it. -/
noncomputable abbrev lowerLegs {C : Type u} (α β : ℝ) (a : C × Bool) (i : C) : List (Leg C) :=
  [⟨⟨1 / 2 - α, 1 / 2 - β / 2⟩, (i, false)⟩, ⟨⟨0, 1 / 4⟩, opposite a⟩, ⟨⟨1, 1 / 4⟩, a⟩,
    ⟨⟨1 / 2 + α, 1 / 2 - β / 2⟩, (i, true)⟩]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The graph has a vertex coloured `w` at the left lower corner of the loop and one coloured `u` at
the right lower corner, joined by the lower side, and nothing else below the centre. -/
structure IsLowerSplit (G : GraphData C S) (g : ℂ → S) (α β : ℝ) (a : C × Bool) (i r : C)
    (u : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)])
    (w : 𝟙_ C ⟶ lineObj [(i, false), opposite a, (r, true)]) : Prop where
  left : ∃ v : Fin G.numVertices, G.IsStar g (lowerBox β ∩ {z | z.re ≤ 1 / 2}) v
    ⟨1 / 2 - α, 1 / 2 - β⟩ [⟨1 / 2 - α, 1 / 2 - β / 2⟩, ⟨0, 1 / 4⟩, ⟨1 / 2, 1 / 2 - β⟩] ∧
      ∃ he : G.ends v = [(i, false), opposite a, (r, true)], G.vertexColour v ≫ castLine he = w
  right : ∃ v : Fin G.numVertices, G.IsStar g (lowerBox β ∩ {z | 1 / 2 ≤ z.re}) v
    ⟨1 / 2 + α, 1 / 2 - β⟩ [⟨1 / 2, 1 / 2 - β⟩, ⟨1, 1 / 4⟩, ⟨1 / 2 + α, 1 / 2 - β / 2⟩] ∧
      ∃ he : G.ends v = [(r, false), a, (i, true)], G.vertexColour v ≫ castLine he = u

section Split

variable [PivotalCategoryB C] [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {g : ℂ → S}
  {α β : ℝ} {a : C × Bool} {i : C}

/-- Parallel strands below the centre are replaced by two vertices joined by one strand. -/
theorem exists_lowerSplit (hβ : 0 < β) (hβα : β < α) (hα : α < 1 / 8) (E : ℂ ≃ᵃ[ℝ] ℂ)
    (hE : ∀ z, E z = ⟨z.re, (1 / 2 - β / 2) * z.im⟩) (himg : E '' unitSquare = lowerBox β)
    (hdE : IsEmbeddedDisc σ U (g ∘ E)) (G : ColouredGraph C σ U) {c : ℝ}
    (hc : c * (1 / 2 - β / 2) = 1 / 4) {y : 𝟙_ C ⟶ lineObj [(i, false), opposite a, a, (i, true)]}
    (hv : HasValue G.toGraphData (g ∘ E) unitSquare [⟨⟨1 / 2 - α, 1⟩, (i, false)⟩,
      ⟨⟨0, c⟩, opposite a⟩, ⟨⟨1, c⟩, a⟩, ⟨⟨1 / 2 + α, 1⟩, (i, true)⟩] y) (r : C)
    (u : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)])
    (w : 𝟙_ C ⟶ lineObj [(i, false), opposite a, (r, true)]) :
    ∃ Γ : ColouredGraph C σ U, G.AgreeOutside Γ.toGraphData ((g ∘ E) '' unitSquare) ∧
      IsLowerSplit Γ.toGraphData g α β a i r u w ∧
      HasValue Γ.toGraphData (g ∘ E) unitSquare [⟨⟨1 / 2 - α, 1⟩, (i, false)⟩,
        ⟨⟨0, c⟩, opposite a⟩, ⟨⟨1, c⟩, a⟩, ⟨⟨1 / 2 + α, 1⟩, (i, true)⟩]
        (glueLines [(i, false), opposite a] [(r, true)] [a, (i, true)] w u) := by
  have hs : 0 < 1 / 2 - β / 2 := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d * (1 / 2 - β / 2) = 1 / 2 - β := ⟨_, div_mul_cancel₀ _ hs.ne'⟩
  have hc0 : 1 / 2 < c := by nlinarith
  have hc1 : c < 2 / 3 := by nlinarith
  have hd0 : 2 / 3 < d := by nlinarith
  have hd1 : d < 1 := by nlinarith
  have hcut : IsCutLegs unitSquare 1 (1 / 2)
      [⟨⟨1 / 2 - α, 1⟩, (i, false)⟩, ⟨⟨0, c⟩, opposite a⟩] [⟨⟨1 / 2, d⟩, (r, true)⟩]
      [⟨⟨1, c⟩, a⟩, ⟨⟨1 / 2 + α, 1⟩, (i, true)⟩] := by
    refine isCutLegs_of_midpoint one_ne_zero (s := ⟨1 / 2, 1⟩) (t := ⟨1 / 2, 0⟩)
      (by rw [unitSquare, interior_box]; constructor <;> norm_num)
      (mem_frontier_box (by norm_num) (by norm_num) (by norm_num))
      (mem_frontier_box (by norm_num) (by norm_num) (by norm_num)) (by simp) (by simp)
      (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, unitSquare, interior_box]
      exact ⟨⟨by norm_num, by linarith, hd1⟩, by simp⟩
    · simp
      exact (hβ.trans hβα).ne'
    · simp
    · simp [cross]
      linarith
    · simp [cross]
      constructor <;> linarith
    · simp [cross]
      nlinarith
    · simp [cross]
      nlinarith
  obtain ⟨Γ, v₁, v₂, hag, hs₁, hs₂, ⟨he₁, hc₁⟩, ⟨he₂, hc₂⟩, -, -, hval⟩ :=
    exists_splitReplace G hdE isPiece_unitSquare (hasLegs_of_hasValue G hdE hv isPiece_unitSquare)
      hcut (z₁ := ⟨1 / 2 - α, d⟩) (z₂ := ⟨1 / 2 + α, d⟩)
      (by rw [interior_inter, interior_lowerSide one_ne_zero, unitSquare, interior_box]
          exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, hd1⟩, by simp; linarith⟩)
      (by rw [interior_inter, interior_upperSide one_ne_zero, unitSquare, interior_box]
          exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, hd1⟩, by simp; linarith⟩)
      w u
  have hre : ∀ z, (E.symm z).re = z.re := fun z => by
    simpa using (congrArg Complex.re (hE (E.symm z))).symm
  have h1 : E '' lowerSide 1 (1 / 2) = {z | z.re ≤ 1 / 2} := by
    rw [← AffineEquiv.coe_toEquiv, Equiv.image_eq_preimage_symm]
    ext z
    simp [hre]
  have h2 : E '' upperSide 1 (1 / 2) = {z | 1 / 2 ≤ z.re} := by
    rw [← AffineEquiv.coe_toEquiv, Equiv.image_eq_preimage_symm]
    ext z
    simp [hre]
  have h3 := isStar_image_affine E hs₁
  have h4 := isStar_image_affine E hs₂
  have hEd : ∀ t, E ⟨t, d⟩ = ⟨t, 1 / 2 - β⟩ := fun t => by rw [hE, mul_comm, hd]
  have hEc : ∀ t, E ⟨t, c⟩ = ⟨t, 1 / 4⟩ := fun t => by rw [hE, mul_comm, hc]
  have hE1 : ∀ t, E ⟨t, 1⟩ = ⟨t, 1 / 2 - β / 2⟩ := fun t => by rw [hE, mul_one]
  rw [image_inter E.injective, himg, h1] at h3
  rw [image_inter E.injective, himg, h2] at h4
  refine ⟨Γ, hag, ⟨⟨v₁, ?_, he₁, hc₁⟩, ⟨v₂, ?_, he₂, hc₂⟩⟩, hval⟩
  · simpa [hEd, hEc, hE1] using h3
  · simpa [hEd, hEc, hE1, revFlip, flipLeg] using h4

end Split

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] {S : Type s} [TopologicalSpace S]
  [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U Q : Set S} {g : ℂ → S} {M : Type*} [AddCommGroup M]
  [Module k M] {f : ColouredGraph C σ U → M}

/-- **Parallel strands below a marked point are resolved** by local functions. -/
theorem IsLocalIn.exists_lowerSplits [IsFusion k C] [Fintype (SimpleClass C)]
    (hf : IsLocalIn k Qᶜ f) (hQU : Qᶜ ⊆ U) (hd : IsEmbeddedDisc σ univ g)
    (hgQ : g '' unitSquare ∩ Q ⊆ {g squareCentre}) {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hα : α < 1 / 8) (G : ColouredGraph C σ U) (a : C × Bool) (i : C)
    (hv : HasValue G.toGraphData g (lowerBox β) (lowerLegs α β a i)
      (linePairing.cup [a, (i, true)]))
    {ι : SimpleClass C → Type*} [∀ r, Fintype (ι r)]
    (x : ∀ r, ι r → (lineObj [a, (i, true)] ⟶ lineObj [(r.out, true)]))
    (y : ∀ r, ι r → (lineObj [(r.out, true)] ⟶ lineObj [a, (i, true)]))
    (hxy : ∀ r, IsDualPair (tracePairing (scalarTraceForm k) (lineObj [(r.out, true)])
      (lineObj [a, (i, true)])) (y r) (x r)) :
    ∃ Γ : ∀ r, ι r → ColouredGraph C σ U,
      (∀ r t, G.AgreeOutside (Γ r t).toGraphData (g '' lowerBox β) ∧
        IsLowerSplit (Γ r t).toGraphData g α β a i r.out (linePairing.unbend (y r t))
          (linePairing.unbend (x r t) ≫ castLine (by simp [revFlip, opposite]))) ∧
      f G = ∑ r, PivotalCategoryB.scalarDim k r.out • ∑ t, f (Γ r t) := by
  have hs : 0 < 1 / 2 - β / 2 := by linarith
  obtain ⟨E, hdet, hE, himg, hdE⟩ := exists_boxChart hd hgQ (a₁ := 0) (a₂ := 1) (b₁ := 0)
    one_pos hs le_rfl le_rfl le_rfl (by linarith) fun hm => by
      have h1 : (1 / 2 : ℝ) ≤ 1 / 2 - β / 2 := hm.2.2
      linarith
  replace hE : ∀ z, E z = ⟨z.re, (1 / 2 - β / 2) * z.im⟩ := fun z => by rw [hE]; simp
  obtain ⟨c, hc⟩ : ∃ c, c * (1 / 2 - β / 2) = 1 / 4 := ⟨_, div_mul_cancel₀ _ hs.ne'⟩
  have hsymm : ∀ t, E.symm ⟨t, 1 / 2 - β / 2⟩ = ⟨t, 1⟩ ∧ E.symm ⟨t, 1 / 4⟩ = ⟨t, c⟩ := fun t =>
    ⟨E.injective (by rw [E.apply_symm_apply, hE, mul_one]),
      E.injective (by rw [E.apply_symm_apply, hE, mul_comm, hc])⟩
  replace himg : E '' unitSquare = lowerBox β := himg
  rw [← himg] at hv ⊢
  have hv' := hasValue_congr ((hasValue_comp_affine_iff E hdet).2 hv) (L' := [⟨⟨1 / 2 - α, 1⟩,
    (i, false)⟩, ⟨⟨0, c⟩, opposite a⟩, ⟨⟨1, c⟩, a⟩, ⟨⟨1 / 2 + α, 1⟩, (i, true)⟩])
    (by simp only [List.map_cons, List.map_nil, moveLeg, hsymm]) (linePairing.cup [a, (i, true)])
    rfl (comp_castLine_heq _ _)
  erw [Category.comp_id] at hv'
  choose Γ hΓ hW hΓv using fun (r : SimpleClass C) (t : ι r) =>
    exists_lowerSplit hβ hβα hα E hE himg (hdE.mono hQU) G hc hv' r.out
      (linePairing.unbend (y r t))
      (linePairing.unbend (x r t) ≫ castLine (by simp [revFlip, opposite]))
  refine ⟨Γ, fun r t => ⟨?_, hW r t⟩, hf.eq_sum_glueLines hdE hv' x y hxy hΓ hΓv⟩
  rw [← image_comp]
  exact hΓ r t

end BordismPresentation.StringNets

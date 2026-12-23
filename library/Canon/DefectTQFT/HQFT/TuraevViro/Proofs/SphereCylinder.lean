/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SphereBall
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SpherePrismValue

/-!
# The cylinder over a sphere has a value that is not zero

The four tetrahedra around a vertex have the sum of the tetrahedron of the other four vertices, so
both factors of the value of the cylinder over a tetrahedral sphere are weights of one tetrahedron,
and there are colourings where they are not zero.

## Main results

* `Supplements.sum_four_around_vertex`: the four tetrahedra around a vertex.
* `Supplements.exists_value_prismFilling_ne_zero`: the value of the cylinder is not zero.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum FieldTheoryResults.SurgeryHQFT
  FurtherProofs.HQFTComparison PreAbstractSimplicialComplex Function
open _root_.StateSum (sideSum sideEdges sideTriangles triangleVertex facetWeight)
open Canon.Stellar (push)
open DefectTQFT (signedTuples)
open scoped Manifold

universe w w' v₁ u₁ v'

noncomputable section

namespace Supplements

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}

section Pattern

variable (R : Reps k γ) (hγ : γ.IsGFusion k) (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
  (σ : Bool) (e : Fin 5 → G)
  {l₁₂ l₁₃ l₁₄ l₂₃ l₂₄ l₃₄ : R.Label}
  (h₁₂ : l₁₂.1 = e 2 * (e 1)⁻¹) (h₁₃ : l₁₃.1 = e 3 * (e 1)⁻¹) (h₁₄ : l₁₄.1 = e 4 * (e 1)⁻¹)
  (h₂₃ : l₂₃.1 = e 3 * (e 2)⁻¹) (h₂₄ : l₂₄.1 = e 4 * (e 2)⁻¹) (h₃₄ : l₃₄.1 = e 4 * (e 3)⁻¹)

/-- The states of the six triangles at the vertex `0`, one after the other. -/
theorem sum_states_around_vertex (ρ : Bool) (s : Fin 5 × Fin 5 → ℕ) (l : Fin 5 × Fin 5 → R.Label) :
    ∑ r ∈ Fintype.piFinset (fun x => if x ∈ insert (3, 4) (insert (2, 4) (insert (2, 3)
        (insert (1, 4) (insert (1, 3) (insert (1, 2) (∅ : Finset (Fin 5 × Fin 5))))))) then
          Finset.range (R.rank (l (triangleVertex x 1, triangleVertex x 2))
            (l (triangleVertex x 0, triangleVertex x 2))
            (l (triangleVertex x 0, triangleVertex x 1))) else {s x}),
      ∏ p ∈ ({1, 2, 3, 4} : Finset (Fin 5)), facetWeight R.gp R.gn ρ p l r =
    ∑ r₀₁₂ ∈ Finset.range (R.rank (l (1, 2)) (l (0, 2)) (l (0, 1))),
      ∑ r₀₁₃ ∈ Finset.range (R.rank (l (1, 3)) (l (0, 3)) (l (0, 1))),
        ∑ r₀₁₄ ∈ Finset.range (R.rank (l (1, 4)) (l (0, 4)) (l (0, 1))),
          ∑ r₀₂₃ ∈ Finset.range (R.rank (l (2, 3)) (l (0, 3)) (l (0, 2))),
            ∑ r₀₂₄ ∈ Finset.range (R.rank (l (2, 4)) (l (0, 4)) (l (0, 2))),
              ∑ r₀₃₄ ∈ Finset.range (R.rank (l (3, 4)) (l (0, 4)) (l (0, 3))),
      signWeight R (!ρ) (l (0, 1)) (l (0, 2)) (l (1, 2)) (l (2, 3)) (l (1, 3)) (l (0, 3))
          (s (0, 4)) r₀₂₃ r₀₁₃ r₀₁₂ *
        signWeight R (!ρ) (l (0, 1)) (l (0, 3)) (l (1, 3)) (l (3, 4)) (l (1, 4)) (l (0, 4))
          (s (0, 2)) r₀₃₄ r₀₁₄ r₀₁₃ *
        signWeight R ρ (l (0, 1)) (l (0, 2)) (l (1, 2)) (l (2, 4)) (l (1, 4)) (l (0, 4))
          (s (0, 3)) r₀₂₄ r₀₁₄ r₀₁₂ *
        signWeight R ρ (l (0, 2)) (l (0, 3)) (l (2, 3)) (l (3, 4)) (l (2, 4)) (l (0, 4))
          (s (0, 1)) r₀₃₄ r₀₂₄ r₀₂₃ := by
  rw [sum_piFinset_insert (by decide)]
  refine Finset.sum_congr rfl fun r₀₁₂ _ => ?_
  rw [sum_piFinset_insert (by decide)]
  refine Finset.sum_congr rfl fun r₀₁₃ _ => ?_
  rw [sum_piFinset_insert (by decide)]
  refine Finset.sum_congr rfl fun r₀₁₄ _ => ?_
  rw [sum_piFinset_insert (by decide)]
  refine Finset.sum_congr rfl fun r₀₂₃ _ => ?_
  rw [sum_piFinset_insert (by decide)]
  refine Finset.sum_congr rfl fun r₀₂₄ _ => ?_
  rw [sum_piFinset_insert (by decide)]
  refine Finset.sum_congr rfl fun r₀₃₄ _ => ?_
  simp only [Finset.notMem_empty, if_false, Fintype.piFinset_singleton, Finset.sum_singleton]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  refine Eq.trans (b := signWeight R ρ (l (0, 2)) (l (0, 3)) (l (2, 3)) (l (3, 4)) (l (2, 4))
      (l (0, 4)) (s (0, 1)) r₀₃₄ r₀₂₄ r₀₂₃ * (signWeight R (!ρ) (l (0, 1)) (l (0, 3)) (l (1, 3))
        (l (3, 4)) (l (1, 4)) (l (0, 4)) (s (0, 2)) r₀₃₄ r₀₁₄ r₀₁₃ * (signWeight R ρ (l (0, 1))
          (l (0, 2)) (l (1, 2)) (l (2, 4)) (l (1, 4)) (l (0, 4)) (s (0, 3)) r₀₂₄ r₀₁₄ r₀₁₂ *
          signWeight R (!ρ) (l (0, 1)) (l (0, 2)) (l (1, 2)) (l (2, 3)) (l (1, 3)) (l (0, 3))
          (s (0, 4)) r₀₂₃ r₀₁₃ r₀₁₂))) ?_ (by ring)
  cases ρ <;> rfl

include hγ hD h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ in
/-- **The four facets around the vertex `0`** have the sum of the fifth, with the other sign, times
the dimension. -/
theorem sum_four_around_vertex (u₂₃₄ u₁₃₄ u₁₂₄ u₁₂₃ : ℕ) :
    ∑ l₀₁ ∈ R.labelsOfDegree (e 1 * (e 0)⁻¹), ∑ l₀₂ ∈ R.labelsOfDegree (e 2 * (e 0)⁻¹),
      ∑ l₀₃ ∈ R.labelsOfDegree (e 3 * (e 0)⁻¹), ∑ l₀₄ ∈ R.labelsOfDegree (e 4 * (e 0)⁻¹),
        R.weight l₀₁ * R.weight l₀₂ * R.weight l₀₃ * R.weight l₀₄ *
        ∑ r₀₁₂ ∈ Finset.range (R.rank l₁₂ l₀₂ l₀₁), ∑ r₀₁₃ ∈ Finset.range (R.rank l₁₃ l₀₃ l₀₁),
          ∑ r₀₁₄ ∈ Finset.range (R.rank l₁₄ l₀₄ l₀₁), ∑ r₀₂₃ ∈ Finset.range (R.rank l₂₃ l₀₃ l₀₂),
            ∑ r₀₂₄ ∈ Finset.range (R.rank l₂₄ l₀₄ l₀₂), ∑ r₀₃₄ ∈ Finset.range (R.rank l₃₄ l₀₄ l₀₃),
      signWeight R σ l₀₁ l₀₂ l₁₂ l₂₃ l₁₃ l₀₃ u₁₂₃ r₀₂₃ r₀₁₃ r₀₁₂ *
        signWeight R σ l₀₁ l₀₃ l₁₃ l₃₄ l₁₄ l₀₄ u₁₃₄ r₀₃₄ r₀₁₄ r₀₁₃ *
        signWeight R (!σ) l₀₁ l₀₂ l₁₂ l₂₄ l₁₄ l₀₄ u₁₂₄ r₀₂₄ r₀₁₄ r₀₁₂ *
        signWeight R (!σ) l₀₂ l₀₃ l₂₃ l₃₄ l₂₄ l₀₄ u₂₃₄ r₀₃₄ r₀₂₄ r₀₂₃ =
      PivotalCategoryB.categoryDim k (R.S 1) *
        signWeight R (!σ) l₁₂ l₁₃ l₂₃ l₃₄ l₂₄ l₁₄ u₂₃₄ u₁₃₄ u₁₂₄ u₁₂₃ := by
  have hne : ∀ g : G, ∃ j, j ∈ R.labelsOfDegree g := fun g =>
    ⟨⟨_, ⟨0, (R.isRepresentative _).nonempty⟩⟩, R.mem_labelsOfDegree.2 rfl⟩
  obtain ⟨i₁, hi₁⟩ := hne (e 1 * (e 0)⁻¹)
  obtain ⟨i₂, hi₂⟩ := hne (e 2 * (e 0)⁻¹)
  obtain ⟨i₃, hi₃⟩ := hne (e 3 * (e 0)⁻¹)
  obtain ⟨i₄, hi₄⟩ := hne (e 4 * (e 0)⁻¹)
  have key := R.isPatternIdentity hγ hD (P := {1, 2, 3, 4}) (by simp) ⟨0, by decide⟩ (!σ)
    (fun a b => e b * (e a)⁻¹) (pairLabels i₁ i₂ i₃ i₄ l₁₂ l₁₃ l₁₄ l₂₃ l₂₄ l₃₄)
    (pairLabels u₂₃₄ u₁₃₄ u₁₂₄ u₁₂₃ 0 0 0 0 0 0) (fun a b c _ _ => by simp [mul_assoc])
    (fun a b hab => by
      fin_cases a <;> fin_cases b <;>
        simp_all [pairLabels, R.mem_labelsOfDegree])
  rw [sideSum, sideSum, show sideEdges ({1, 2, 3, 4} : Finset (Fin 5)) =
      insert (0, 1) (insert (0, 2) (insert (0, 3) (insert (0, 4) ∅))) by decide,
    show sideTriangles ({1, 2, 3, 4} : Finset (Fin 5)) = insert (3, 4) (insert (2, 4)
      (insert (2, 3) (insert (1, 4) (insert (1, 3) (insert (1, 2) ∅))))) by decide,
    show sideEdges ({1, 2, 3, 4} : Finset (Fin 5))ᶜ = ∅ by decide,
    show sideTriangles ({1, 2, 3, 4} : Finset (Fin 5))ᶜ = ∅ by decide,
    show ({1, 2, 3, 4} : Finset (Fin 5))ᶜ = {0} by decide, if_pos (by decide), if_neg (by decide),
    inv_mul_eq_iff_eq_mul₀ hD] at key
  simp only [sum_states_around_vertex, Bool.not_not] at key
  refine Eq.trans ?_ (key.trans (congrArg _ ?_))
  · rw [sum_piFinset_insert (by decide)]
    refine Finset.sum_congr rfl fun l₀₁ _ => ?_
    rw [sum_piFinset_insert (by decide)]
    refine Finset.sum_congr rfl fun l₀₂ _ => ?_
    rw [sum_piFinset_insert (by decide)]
    refine Finset.sum_congr rfl fun l₀₃ _ => ?_
    rw [sum_piFinset_insert (by decide)]
    refine Finset.sum_congr rfl fun l₀₄ _ => ?_
    simp only [Finset.notMem_empty, if_false, Fintype.piFinset_singleton, Finset.sum_singleton]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_empty, mul_one,
      ← mul_assoc, ← mul_assoc]
    rfl
  · simp only [Finset.notMem_empty, if_false, Fintype.piFinset_singleton, Finset.sum_singleton,
      Finset.prod_empty, one_mul, Finset.prod_singleton]
    cases σ <;> rfl

end Pattern

section Value

variable {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
  (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0) {Y : XManifold.{0} X x 2}
  (f : (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization ≃ₜ Y.M)
  (hC : (tetrahedralSurface f).IsOfClass (𝓡 2) 1)
  (η : ∀ v, Path (Y.charMap ((tetrahedralSurface f).vertex v)) x)

/-- A tetrahedral sphere has a colouring where the weight of a tetrahedron of the given sign is not
zero. -/
theorem exists_col_signWeight_ne_zero (ρ : Bool) :
    ∃ (c : (⟨tetrahedralSurface f, hC, η⟩ : Mark x Y).Col φ (Reps.ofFamily hγ n S hS))
      (lab : Fin 4 → Fin 4 → (Reps.ofFamily hγ n S hS).Label) (sta : Fin 4 → Fin 4 → Fin 4 → ℕ),
      (∀ t, Mark.label φ (Reps.ofFamily hγ n S hS) _ c.1 t = lab t.1.1 t.1.2) ∧
      (∀ t, (c.2 t : ℕ) = sta t.1.1 t.1.2.1 t.1.2.2) ∧
      signWeight (Reps.ofFamily hγ n S hS) ρ (lab 0 1) (lab 0 2) (lab 1 2) (lab 2 3) (lab 1 3)
        (lab 0 3) (sta 1 2 3) (sta 0 2 3) (sta 0 1 3) (sta 0 1 2) ≠ 0 := by
  let R := Reps.ofFamily hγ n S hS
  let m : Mark x Y := ⟨tetrahedralSurface f, hC, η⟩
  have hT3 : ∀ u v w : Fin 4, ({u, v, w} : Finset (Fin 4)) ∈ m.T.faces := fun u v w =>
    ⟨Finset.insert_nonempty _ _, by decide +revert⟩
  set g : Fin 4 → Fin 4 → G := fun u v => m.deg φ u v
  obtain ⟨la, lb, lc, ld, le, lf, i₀, i₂, ⟨ha, hb, hc, hd, hle, hf⟩, ⟨r₀, r₁, r₂, r₃⟩, hne⟩ :=
    exists_signWeight_ne_zero (R := R) hγ ρ (g₀₁ := g 0 1) (g₀₂ := g 0 2) (g₁₂ := g 1 2)
      (g₂₃ := g 2 3) (g₁₃ := g 1 3) (g₀₃ := g 0 3)
      (edgeDegree_trans φ m.T _ m.path (hT3 1 2 3)) (edgeDegree_trans φ m.T _ m.path (hT3 0 2 3))
      (edgeDegree_trans φ m.T _ m.path (hT3 0 1 2))
  let lab : Fin 4 → Fin 4 → R.Label := fun u v =>
    if u = 0 then (if v = 1 then la else if v = 2 then lb else lf)
    else if u = 1 then (if v = 2 then lc else le) else ld
  let sta : Fin 4 → Fin 4 → Fin 4 → ℕ := fun u v w =>
    if u = 1 then i₀ else if v = 2 then 0 else if w = 3 then i₂ else 0
  have hlab : ∀ u v : Fin 4, u < v → (lab u v).1 = g u v := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | assumption
  have hsta : ∀ u v w : Fin 4, u < v → v < w →
      sta u v w < R.rank (lab v w) (lab u w) (lab u v) := by
    intro u v w huv hvw
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | skip
    all_goals
      fin_cases w <;> first | exact absurd hvw (by decide) | assumption
  choose ℓ hℓ using fun a : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
    exists_sigma_eq (hlab a.1.1 a.1.2 a.2.1)
  exact ⟨⟨ℓ, fun t => ⟨sta t.1.1 t.1.2.1 t.1.2.2, by
    show _ < R.rank (m.label φ R ℓ t.edge0) (m.label φ R ℓ t.edge1) (m.label φ R ℓ t.edge2)
    rw [show m.label φ R ℓ t.edge0 = lab t.1.2.1 t.1.2.2 from hℓ _,
      show m.label φ R ℓ t.edge1 = lab t.1.1 t.1.2.2 from hℓ _,
      show m.label φ R ℓ t.edge2 = lab t.1.1 t.1.2.1 from hℓ _]
    exact hsta _ _ _ t.2.1 t.2.2.1⟩⟩, lab, sta, hℓ, fun _ => rfl, hne⟩

variable (ε : (spherePrism f).Simplex 3 → ℤˣ)
  (hε : Manifold.IsFundamentalCycle Y.cylinderCobordism.orientation.toOrientation
    (TriangulationB.signedChain (X := Y.cylinderCobordism.W) (spherePrism f) ε))
  (p : ∀ v, Path (Y.cylinderCobordism.charMap
    (TriangulationB.vertex (X := Y.cylinderCobordism.W) (spherePrism f) v)) x)
  (hp₀ : ∀ v, ∃ h : Y.cylinderCobordism.xBase₀.charMap ((tetrahedralSurface f).vertex v) =
      Y.cylinderCobordism.charMap (TriangulationB.vertex (X := Y.cylinderCobordism.W)
        (spherePrism f) (Fin.castAdd 4 v)),
    ((p (Fin.castAdd 4 v)).cast h rfl).Homotopic (η v))
  (hp₁ : ∀ v, ∃ h : Y.cylinderCobordism.xBase₁.charMap ((tetrahedralSurface f).vertex v) =
      Y.cylinderCobordism.charMap (TriangulationB.vertex (X := Y.cylinderCobordism.W)
        (spherePrism f) (Fin.natAdd 4 v)),
    ((p (Fin.natAdd 4 v)).cast h rfl).Homotopic (η v))

include hD in
/-- **The value of the cylinder in twelve tetrahedra is not zero.** -/
theorem exists_value_prismFilling_ne_zero : ∃ c₀ c₁,
    (prismFilling f hC η ε hε p hp₀ hp₁).value φ (Reps.ofFamily hγ n S hS) c₁ c₀ ≠ 0 := by
  let R := Reps.ofFamily hγ n S hS
  obtain ⟨σ, hw, hw'⟩ := exists_sign_prismNamed f ε hε.2.1
  obtain ⟨c₀, lab₀, sta₀, hl₀, hs₀, h₀⟩ := exists_col_signWeight_ne_zero φ hγ hS f hC η σ
  obtain ⟨c₁, lab₁, sta₁, hl₁, hs₁, h₁⟩ := exists_col_signWeight_ne_zero φ hγ hS f hC η !σ
  have : Nonempty R.Label := ⟨lab₀ 0 0⟩
  let κ : ℕ × ℕ → R.Label := fun y => if y.1 < 4 then lab₀ (Fin.ofNat 4 y.1) (Fin.ofNat 4 y.2) else
    lab₁ (Fin.ofNat 4 y.1) (Fin.ofNat 4 y.2)
  let τ : ℕ × ℕ × ℕ → ℕ := fun y => if y.1 < 4 then
    sta₀ (Fin.ofNat 4 y.1) (Fin.ofNat 4 y.2.1) (Fin.ofNat 4 y.2.2) else
      sta₁ (Fin.ofNat 4 y.1) (Fin.ofNat 4 y.2.1) (Fin.ofNat 4 y.2.2)
  have hb : ∀ v : Fin 4, (Fin.castAdd 4 v).val < 4 ∧ Fin.ofNat 4 (Fin.castAdd 4 v).val = v := by
    decide
  have ht : ∀ v : Fin 4, ¬(Fin.natAdd 4 v).val < 4 ∧ Fin.ofNat 4 (Fin.natAdd 4 v).val = v := by
    decide
  have hκ₀ : ∀ t, κ (layerEdge f (Fin.castAdd 4) t) = Mark.label φ R _ c₀.1 t := fun t =>
    (if_pos (hb _).1).trans ((congrArg₂ lab₀ (hb _).2 (hb _).2).trans (hl₀ t).symm)
  have hκ₁ : ∀ t, κ (layerEdge f (Fin.natAdd 4) t) = Mark.label φ R _ c₁.1 t := fun t =>
    (if_neg (ht _).1).trans ((congrArg₂ lab₁ (ht _).2 (ht _).2).trans (hl₁ t).symm)
  have hτ₀ : ∀ t, τ (layerTriangle f (Fin.castAdd 4) t) = c₀.2 t := fun t =>
    (if_pos (hb _).1).trans ((congr (congrArg₂ sta₀ (hb _).2 (hb _).2) (hb _).2).trans (hs₀ t).symm)
  have hτ₁ : ∀ t, τ (layerTriangle f (Fin.natAdd 4) t) = c₁.2 t := fun t =>
    (if_neg (ht _).1).trans ((congr (congrArg₂ sta₁ (ht _).2 (ht _).2) (ht _).2).trans (hs₁ t).symm)
  have hsum := (FieldTheoryResults.RimSystem.rimValue_markFrozen φ hγ hS
    (prismFilling f hC η ε hε p hp₀ hp₁) c₀ c₁).symm.trans
      (rimValue_prismFilling φ hγ hS hD f hC η ε hε p hp₀ hp₁ κ τ c₀ c₁ hκ₀ hκ₁ hτ₀ hτ₁ σ hw hw')
  have hdeg := degree_prismEnds φ hγ hS f hC η ε hε p hp₀ hp₁ κ c₀ c₁ hκ₀ hκ₁
  set P := prismPotential φ f p
  have hcone : coneSum R σ P κ τ = PivotalCategoryB.categoryDim k (S 1) *
      signWeight R (!σ) (κ (4, 5)) (κ (4, 6)) (κ (5, 6)) (κ (6, 7)) (κ (5, 7)) (κ (4, 7))
        (τ (5, 6, 7)) (τ (4, 6, 7)) (τ (4, 5, 7)) (τ (4, 5, 6)) :=
    sum_four_around_vertex R hγ hD σ ![P 0, P 4, P 5, P 6, P 7] (hdeg (4, 5) (by decide))
      (hdeg (4, 6) (by decide)) (hdeg (4, 7) (by decide)) (hdeg (5, 6) (by decide))
      (hdeg (5, 7) (by decide)) (hdeg (6, 7) (by decide)) _ _ _ _
  refine ⟨c₀, c₁, left_ne_zero_of_mul (hsum.trans_ne ?_)⟩
  rw [hcone]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hD)) (mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun y _ => weight_ne_zero R hγ _)
    (mul_ne_zero h₀ (mul_ne_zero hD h₁)))

end Value

end Supplements

end

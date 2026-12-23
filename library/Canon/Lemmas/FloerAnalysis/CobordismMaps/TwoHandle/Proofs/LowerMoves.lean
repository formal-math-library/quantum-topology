/-
Moves of the incoming diagram do not change the two-handle map.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.LeftCycle
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.Proofs.StepMoves

/-!
# Moves of the incoming diagram

In a quadruple `(α', α, β, γ)` the triangle maps of the moves `α' ∼ α` commute on homology with
the two-handle maps of `(α, β, γ)` and `(α', β, γ)`; in a quadruple `(α, β', β, γ)` the map of the
move of the middle family followed by that of `(α, β, γ)` is that of `(α, β', γ)`.  Where the
moves are those of the triangle steps of the systems they are the identity, so the two-handle
maps are equal.

## Main results

* `FloerAnalysis.TwoHandle.lowerCoefficient_eq_entry`: the coefficients of a lower step on hat.
* `FloerAnalysis.TwoHandle.inducesMove_of_lowerSteps`: lower steps give a move in the system.
* `FloerAnalysis.TwoHandle.twoHandleMap_eq_of_lowerMoves`: moves of the first family.
* `FloerAnalysis.TwoHandle.twoHandleMap_eq_of_middleMove`: moves of the middle family.
-/

noncomputable section

open scoped Manifold ContDiff Polynomial TensorProduct
open HeegaardFloer Set

namespace FloerAnalysis.TwoHandle

variable {Q : MultiDiagram 4} [Subsingleton (Fin Q.k)] {Δ : MultiAnalyticData Q} {m : Fin Q.k}
  {X X' : BasedThreeManifold}
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}

section Step

variable {i j l : Fin 4} {hij : i < j} {hjl : j < l} {E : PairEmbedding X Δ m hjl}
  {E' : PairEmbedding X Δ m (hij.trans hjl)}

/-- Off negative multiplicities only the part of level `0` of the corner is seen on hat. -/
private theorem sum_count_eq_entry [Finite (Q.Generator i l)]
    (hneg : ∀ (q : Q.Generator i j) (x : Q.Generator j l) (v : Q.Generator i l) (n : ℤ), n < 0 →
      triangleLevelCount (range ∘ Q.curve i) (range ∘ Q.curve j) (range ∘ Q.curve l) (Q.w m)
        (K i j l) q.1 x.1 v.1 n = 0)
    (θ : Q.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2) (x : Q.Generator j l) (y : Q.Generator i l) :
    (θ.sum fun q e => e * triangleLevelCount (range ∘ Q.curve i) (range ∘ Q.curve j)
        (range ∘ Q.curve l) (Q.w m) (K i j l) q.1.1 x.1 y.1 (0 + (q.2 : ℤ))) =
      entryCoeff (withCycleLeft (HS.tri Q K i j l) (topPart (Q.Generator i j) θ)) x y 0 := by
  classical
  rw [entryCoeff_zero]
  induction θ using Finsupp.induction_linear with
  | zero => simp [TensorProduct.zero_tmul]
  | add u u' hu hu' =>
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    exact (congrArg₂ (· + ·) hu hu').trans (by
      simp only [withCycleLeft_apply, map_add, TensorProduct.add_tmul, Finsupp.add_apply])
  | single p r =>
    obtain ⟨q, k, hk⟩ := p
    rw [Finsupp.sum_single_index (zero_mul _), zero_add]
    rcases (show k ≤ 0 from hk).lt_or_eq with h | rfl
    · have hx := topPart_single_of_neg (i := ⟨k, hk⟩) q h r
      refine (mul_eq_zero_of_right r (hneg q x y k h)).trans ?_
      simp [hx, TensorProduct.zero_tmul]
    · have hx := topPart_single_zero q hk r
      rw [hx, withCycleLeft_apply, ← TensorProduct.smul_tmul', map_smul, Finsupp.smul_apply,
        smul_eq_mul]
      exact congrArg (r * ·) ((entryCoeff_withCycle_single (K := K) m q x y).symm.trans
        (entryCoeff_zero _ _ _))

/-- **On hat the coefficients of a lower step are the entries of the triangle map** with the part
of level `0` of the corner in the first place. -/
theorem lowerCoefficient_eq_entry [Finite (Q.Generator i l)] {s : X.SpinClass}
    (σ : LowerTriangleStep Flavour.hat s E.diagram (J j l) E'.diagram (J i l))
    (hthird : σ.third = Q.curve i) (hequiv : ∀ p, σ.surfaceEquiv p = p)
    (hneg : ∀ (q : Q.Generator i j) (x : Q.Generator j l) (v : Q.Generator i l) (n : ℤ), n < 0 →
      triangleLevelCount (range ∘ Q.curve i) (range ∘ Q.curve j) (range ∘ Q.curve l) (Q.w m)
        (K i j l) q.1 x.1 v.1 n = 0)
    (θ : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ E.diagram.lower)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (θ' : Q.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2) (hθ : HEq θ θ')
    (x : E.diagram.spinGenerators s) (y : E'.diagram.spinGenerators s) :
    σ.coefficient (K i j l) θ x y 0 =
      entryCoeff (withCycleLeft (HS.tri Q K i j l) (topPart (Q.Generator i j) θ')) x.1 y.1 0 := by
  classical
  obtain ⟨⟨third, _⟩, e, _⟩ := σ
  dsimp only at hthird hequiv θ
  subst hthird
  obtain rfl := eq_of_heq hθ
  have hid : (e : Q.Surface → Q.Surface) = id := funext hequiv
  refine (finsum_eq_single _ (y.1 : Q.Generator i l) fun v hv => if_neg fun hc => hv ?_).trans
    ((if_pos ?_).trans (sum_count_eq_entry hneg θ x.1 y.1))
  · exact Subtype.ext ((carries_id_iff v.1 y.1.1).1 (hid ▸ hc)).symm
  · exact hid.symm ▸ (carries_id_iff y.1.1 y.1.1).2 rfl

variable (hJ : J j l ∈ GenericPaths E.diagram) (hJ' : J i l ∈ GenericPaths E'.diagram)
  {Φ : ∀ (s : X.SpinClass) (n n' : FloerVertex X Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- **Lower steps give a move in the system**, when their triangles keep the structures. -/
theorem inducesMove_of_lowerSteps [Finite (Q.Generator i l)]
    (σ : ∀ s, LowerTriangleStep Flavour.hat s E.diagram (J j l) E'.diagram (J i l))
    (hthird : ∀ s, (σ s).third = Q.curve i) (hequiv : ∀ s p, (σ s).surfaceEquiv p = p)
    (hneg : ∀ (q : Q.Generator i j) (x : Q.Generator j l) (v : Q.Generator i l) (n : ℤ), n < 0 →
      triangleLevelCount (range ∘ Q.curve i) (range ∘ Q.curve j) (range ∘ Q.curve l) (Q.w m)
        (K i j l) q.1 x.1 v.1 n = 0)
    (θ : Q.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (hlabel : ∀ (x : Q.Generator j l) (y : Q.Generator i l),
      withCycleLeft (HS.tri Q K i j l) (topPart (Q.Generator i j) θ) (Finsupp.single x 1) y ≠ 0 →
        spinLabel E.diagram x = spinLabel E'.diagram y)
    (θs : ∀ s, ↥(torus (range ∘ (σ s).third) ∩ torus (range ∘ E.diagram.lower)) ×
      ↥(Iic (0 : ℤ)) →₀ ZMod 2) (hθ : ∀ s, HEq (θs s) θ)
    (hmap : ∀ s, InducesOnHomology
      (levelMap ((σ s).coefficient (K i j l) (θs s)) Flavour.hat.levels)
      (Φ s
        (diagramVertex (E.reading hJ).diagram (E.reading hJ).path
          (E.reading hJ).inclusion_basepoint (E.reading hJ).isAdmissible
          (E.reading hJ).mem_generic s)
        (diagramVertex (E'.reading hJ').diagram (E'.reading hJ').path
          (E'.reading hJ').inclusion_basepoint (E'.reading hJ').isAdmissible
          (E'.reading hJ').mem_generic s)).toLinearMap) :
    InducesMove (A := E.reading hJ) (B := E'.reading hJ')
      (withCycleLeft (HS.tri Q K i j l) (topPart (Q.Generator i j) θ)) Φ where
  label := hlabel
  induces s := FlavourLevels.levelMap_hat_congr (fun x y =>
    lowerCoefficient_eq_entry (hij := hij) (σ s) (hthird s) (hequiv s) hneg (θs s) θ (hθ s) x y) ▸
      hmap s

end Step

section Quadruple

variable {Φ : ∀ (s : X.SpinClass) (n n' : FloerVertex X Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ' : ∀ (s : X'.SpinClass) (n n' : FloerVertex X' Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  (hΦ : ∀ s, IsTransitiveSystem (Φ s)) (hΦ' : ∀ s, IsTransitiveSystem (Φ' s))
  (h : HS.TriangleFacts Q ∅ J K)

/-- **Moves of the first family**: in a quadruple `(α', α, β, γ)` with moves of the systems from
`(α, β)` to `(α', β)` and from `(α, γ)` to `(α', γ)` the two-handle maps agree. -/
theorem twoHandleMap_eq_of_lowerMoves
    {E : PairEmbedding X Δ m (show (1 : Fin 4) < 2 by decide)}
    {E' : PairEmbedding X' Δ m (show (1 : Fin 4) < 3 by decide)}
    {F : PairEmbedding X Δ m (show (0 : Fin 4) < 2 by decide)}
    {F' : PairEmbedding X' Δ m (show (0 : Fin 4) < 3 by decide)}
    (g : J 1 2 ∈ GenericPaths E.diagram) (g' : J 1 3 ∈ GenericPaths E'.diagram)
    (k : J 0 2 ∈ GenericPaths F.diagram) (k' : J 0 3 ∈ GenericPaths F'.diagram)
    (η : LinearMap.ker (pairDifferential Q J (show (0 : Fin 4) < 1 by decide)))
    (θ : LinearMap.ker (pairDifferential Q J (show (2 : Fin 4) < 3 by decide)))
    (hmove : InducesMove (A := E.reading g) (B := F.reading k)
      (withCycleLeft (HS.tri Q K 0 1 2) η.1) Φ)
    (hmove' : InducesMove (A := E'.reading g') (B := F'.reading k')
      (withCycleLeft (HS.tri Q K 0 1 3) η.1) Φ') :
    twoHandleMap g g' hΦ hΦ'
        (isTriangleChainMap_of_triangleFacts h (show (1 : Fin 4) < 2 by decide)
          (show (2 : Fin 4) < 3 by decide)) θ =
      twoHandleMap k k' hΦ hΦ'
        (isTriangleChainMap_of_triangleFacts h (show (0 : Fin 4) < 2 by decide)
          (show (2 : Fin 4) < 3 by decide)) θ := by
  obtain ⟨H, -, hH⟩ := (h _ (HS.isLevelSystem_zero Q)).2
  have hg := withCycle_comm (isTriangleChainMap_of_triangleFacts h
    (show (1 : Fin 4) < 2 by decide) (show (2 : Fin 4) < 3 by decide)) θ
  have hk := withCycle_comm (isTriangleChainMap_of_triangleFacts h
    (show (0 : Fin 4) < 2 by decide) (show (2 : Fin 4) < 3 by decide)) θ
  have he := withCycleLeft_comm (isTriangleChainMap_of_triangleFacts h
    (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 2 by decide)) η
  have he' := withCycleLeft_comm (isTriangleChainMap_of_triangleFacts h
    (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 3 by decide)) η
  have hcomm : homologyMap _ hk ∘ₗ homologyMap _ he = homologyMap _ he' ∘ₗ homologyMap _ hg :=
    homologyMap_withCycle_comm
      (isTriangleChainMap_of_triangleFacts h (show (0 : Fin 4) < 1 by decide)
        (show (1 : Fin 4) < 2 by decide))
      (isTriangleChainMap_of_triangleFacts h (show (0 : Fin 4) < 2 by decide)
        (show (2 : Fin 4) < 3 by decide))
      (isTriangleChainMap_of_triangleFacts h (show (1 : Fin 4) < 2 by decide)
        (show (2 : Fin 4) < 3 by decide))
      (isTriangleChainMap_of_triangleFacts h (show (0 : Fin 4) < 1 by decide)
        (show (1 : Fin 4) < 3 by decide)) hH η θ
  exact readingMap_eq_of_commuting (C := E.reading g) (A := E'.reading g') (B := F'.reading k')
    (C' := F.reading k) hΦ hΦ' he he' hg hk hcomm.symm hmove' hmove

/-- **A move of the middle family**: in a quadruple `(α, β', β, γ)` with a move of the system from
`(α, β')` to `(α, β)` the two-handle map of `(α, β, γ)` is that of `(α, β', γ)` at the product of
the cycles. -/
theorem twoHandleMap_eq_of_middleMove
    {E₁ : PairEmbedding X Δ m (show (0 : Fin 4) < 1 by decide)}
    {E₂ : PairEmbedding X Δ m (show (0 : Fin 4) < 2 by decide)}
    {E₃ : PairEmbedding X' Δ m (show (0 : Fin 4) < 3 by decide)}
    (h₁ : J 0 1 ∈ GenericPaths E₁.diagram) (h₂ : J 0 2 ∈ GenericPaths E₂.diagram)
    (h₃ : J 0 3 ∈ GenericPaths E₃.diagram)
    (θ₁ : LinearMap.ker (pairDifferential Q J (show (1 : Fin 4) < 2 by decide)))
    (θ₂ : LinearMap.ker (pairDifferential Q J (show (2 : Fin 4) < 3 by decide)))
    (θ₃ : LinearMap.ker (pairDifferential Q J (show (1 : Fin 4) < 3 by decide)))
    (hprod : HS.tri Q K 1 2 3 (θ₁.1 ⊗ₜ θ₂.1) - θ₃.1 ∈
      LinearMap.range (pairDifferential Q J (show (1 : Fin 4) < 3 by decide)))
    (hmove : InducesMove (A := E₁.reading h₁) (B := E₂.reading h₂)
      (withCycle (HS.tri Q K 0 1 2) θ₁.1) Φ) :
    twoHandleMap h₂ h₃ hΦ hΦ'
        (isTriangleChainMap_of_triangleFacts h (show (0 : Fin 4) < 2 by decide)
          (show (2 : Fin 4) < 3 by decide)) θ₂ =
      twoHandleMap h₁ h₃ hΦ hΦ'
        (isTriangleChainMap_of_triangleFacts h (show (0 : Fin 4) < 1 by decide)
          (show (1 : Fin 4) < 3 by decide)) θ₃ := by
  have hid : twoHandleMap h₁ h₂ hΦ hΦ (isTriangleChainMap_of_triangleFacts h
      (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 2 by decide)) θ₁ = LinearMap.id :=
    readingMap_eq_id hΦ _ hmove
  exact (LinearMap.comp_id _).symm.trans ((congrArg (LinearMap.comp _) hid.symm).trans
    (twoHandleMap_comp hΦ hΦ h₁ h₂ h₃ hΦ' h θ₁ θ₂ θ₃ hprod))

end Quadruple

end FloerAnalysis.TwoHandle

end

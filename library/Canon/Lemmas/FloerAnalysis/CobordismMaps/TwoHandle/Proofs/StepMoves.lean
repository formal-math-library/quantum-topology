/-
A slide of the framings in a quadruple does not change the two-handle map.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.SystemMoves
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.Proofs.PairReadings
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology

/-!
# Triangle steps in a quadruple

When the pairs `(α, γ)` and `(α, γ')` of a quadruple are diagrams of one based manifold, joined
for every structure by the triangle step with third family `γ'`, the triangle map at a
representative of the top generator is, on hat, the map of the step.  So if the steps give the
isomorphisms of the system, the two-handle maps of `(α, β, γ)` and `(α, β, γ')` are equal.

## Main results

* `FloerAnalysis.TwoHandle.coefficient_eq_entry`: the coefficients of the step on hat.
* `FloerAnalysis.TwoHandle.inducesMove_of_steps`: steps give a move in the system.
* `FloerAnalysis.TwoHandle.twoHandleMap_eq_of_inducesMove`: invariance under the slide.
-/

noncomputable section

open scoped Manifold ContDiff Polynomial TensorProduct
open HeegaardFloer Set

namespace FloerAnalysis.TwoHandle

variable {Q : MultiDiagram 4} [Subsingleton (Fin Q.k)] {Δ : MultiAnalyticData Q} {m : Fin Q.k}
  {X X' : BasedThreeManifold} {i j l : Fin 4} {hij : i < j} {hjl : j < l}
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}

/-- Off negative multiplicities only the part of level `0` of the corner is seen on hat. -/
private theorem sum_count_eq_entry [Finite (Q.Generator i l)]
    (hneg : ∀ (x : Q.Generator i j) (q : Q.Generator j l) (v : Q.Generator i l) (n : ℤ), n < 0 →
      triangleLevelCount (range ∘ Q.curve i) (range ∘ Q.curve j) (range ∘ Q.curve l) (Q.w m)
        (K i j l) x.1 q.1 v.1 n = 0)
    (θ : Q.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2) (x : Q.Generator i j) (y : Q.Generator i l) :
    (θ.sum fun q e => e * triangleLevelCount (range ∘ Q.curve i) (range ∘ Q.curve j)
        (range ∘ Q.curve l) (Q.w m) (K i j l) x.1 q.1.1 y.1 (0 + (q.2 : ℤ))) =
      entryCoeff (withCycle (HS.tri Q K i j l) (topPart (Q.Generator j l) θ)) x y 0 := by
  classical
  rw [entryCoeff_zero]
  induction θ using Finsupp.induction_linear with
  | zero => simp [TensorProduct.tmul_zero]
  | add u u' hu hu' =>
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    exact (congrArg₂ (· + ·) hu hu').trans (by
      simp only [withCycle_apply, map_add, TensorProduct.tmul_add, Finsupp.add_apply])
  | single p r =>
    obtain ⟨q, k, hk⟩ := p
    rw [Finsupp.sum_single_index (zero_mul _), zero_add]
    rcases (show k ≤ 0 from hk).lt_or_eq with h | rfl
    · have hx := topPart_single_of_neg (i := ⟨k, hk⟩) q h r
      refine (mul_eq_zero_of_right r (hneg x q y k h)).trans ?_
      simp [hx, TensorProduct.tmul_zero]
    · have hx := topPart_single_zero q hk r
      rw [hx, withCycle_apply, TensorProduct.tmul_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact congrArg (r * ·) ((entryCoeff_withCycle_single (K := K) m x q y).symm.trans
        (entryCoeff_zero _ _ _))

section Step

variable {E : PairEmbedding X Δ m hij} {E' : PairEmbedding X Δ m (hij.trans hjl)}
  {s : X.SpinClass}

/-- **On hat the coefficients of a step are the entries of the triangle map** with the part of
level `0` of the corner, as rigid triangles are not negative at the basepoint. -/
theorem coefficient_eq_entry [Finite (Q.Generator i l)]
    (σ : UpperTriangleStep Flavour.hat s E.diagram (J i j) E'.diagram (J i l))
    (hthird : σ.third = Q.curve l) (hequiv : ∀ p, σ.surfaceEquiv p = p)
    (hneg : ∀ (x : Q.Generator i j) (q : Q.Generator j l) (v : Q.Generator i l) (n : ℤ), n < 0 →
      triangleLevelCount (range ∘ Q.curve i) (range ∘ Q.curve j) (range ∘ Q.curve l) (Q.w m)
        (K i j l) x.1 q.1 v.1 n = 0)
    (θ : ↥(torus (range ∘ E.diagram.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (θ' : Q.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2) (hθ : HEq θ θ')
    (x : E.diagram.spinGenerators s) (y : E'.diagram.spinGenerators s) :
    σ.coefficient (K i j l) θ x y 0 =
      entryCoeff (withCycle (HS.tri Q K i j l) (topPart (Q.Generator j l) θ')) x.1 y.1 0 := by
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

end Step

section Move

variable {E : PairEmbedding X Δ m hij} {E' : PairEmbedding X Δ m (hij.trans hjl)}
  (hJ : J i j ∈ GenericPaths E.diagram) (hJ' : J i l ∈ GenericPaths E'.diagram)
  {Φ : ∀ (s : X.SpinClass) (n n' : FloerVertex X Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- **Steps give a move in the system**, when their triangles keep the structures. -/
theorem inducesMove_of_steps [Finite (Q.Generator i l)]
    (σ : ∀ s, UpperTriangleStep Flavour.hat s E.diagram (J i j) E'.diagram (J i l))
    (hthird : ∀ s, (σ s).third = Q.curve l) (hequiv : ∀ s p, (σ s).surfaceEquiv p = p)
    (hneg : ∀ (x : Q.Generator i j) (q : Q.Generator j l) (v : Q.Generator i l) (n : ℤ), n < 0 →
      triangleLevelCount (range ∘ Q.curve i) (range ∘ Q.curve j) (range ∘ Q.curve l) (Q.w m)
        (K i j l) x.1 q.1 v.1 n = 0)
    (θ : Q.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (hlabel : ∀ (x : Q.Generator i j) (y : Q.Generator i l),
      withCycle (HS.tri Q K i j l) (topPart (Q.Generator j l) θ) (Finsupp.single x 1) y ≠ 0 →
        spinLabel E.diagram x = spinLabel E'.diagram y)
    (θs : ∀ s, ↥(torus (range ∘ E.diagram.upper) ∩ torus (range ∘ (σ s).third)) ×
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
      (withCycle (HS.tri Q K i j l) (topPart (Q.Generator j l) θ)) Φ where
  label := hlabel
  induces s := FlavourLevels.levelMap_hat_congr (fun x y =>
    coefficient_eq_entry (hjl := hjl) (σ s) (hthird s) (hequiv s) hneg (θs s) θ (hθ s) x y) ▸ hmap s

end Move

section Quadruple

variable {E₁ : PairEmbedding X Δ m (show (0 : Fin 4) < 1 by decide)}
  {E₂ : PairEmbedding X' Δ m (show (0 : Fin 4) < 2 by decide)}
  {E₃ : PairEmbedding X' Δ m (show (0 : Fin 4) < 3 by decide)}
  (h₁ : J 0 1 ∈ GenericPaths E₁.diagram) (h₂ : J 0 2 ∈ GenericPaths E₂.diagram)
  (h₃ : J 0 3 ∈ GenericPaths E₃.diagram)
  {Φ : ∀ (s : X.SpinClass) (n n' : FloerVertex X Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ' : ∀ (s : X'.SpinClass) (n n' : FloerVertex X' Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  (hΦ : ∀ s, IsTransitiveSystem (Φ s)) (hΦ' : ∀ s, IsTransitiveSystem (Φ' s))
  (h : HS.TriangleFacts Q ∅ J K)

/-- **A slide of the framings keeps the two-handle map**: the cycle of the slid triple is the
product with the cycle of the move. -/
theorem twoHandleMap_eq_of_inducesMove
    (θ₁ : LinearMap.ker (pairDifferential Q J (show (1 : Fin 4) < 2 by decide)))
    (θ₂ : LinearMap.ker (pairDifferential Q J (show (2 : Fin 4) < 3 by decide)))
    (θ₃ : LinearMap.ker (pairDifferential Q J (show (1 : Fin 4) < 3 by decide)))
    (hprod : HS.tri Q K 1 2 3 (θ₁.1 ⊗ₜ θ₂.1) - θ₃.1 ∈
      LinearMap.range (pairDifferential Q J (show (1 : Fin 4) < 3 by decide)))
    (hmove : InducesMove (A := E₂.reading h₂) (B := E₃.reading h₃)
      (withCycle (HS.tri Q K 0 2 3) θ₂.1) Φ') :
    twoHandleMap h₁ h₂ hΦ hΦ'
        (isTriangleChainMap_of_triangleFacts h (show (0 : Fin 4) < 1 by decide)
          (show (1 : Fin 4) < 2 by decide)) θ₁ =
      twoHandleMap h₁ h₃ hΦ hΦ'
        (isTriangleChainMap_of_triangleFacts h (show (0 : Fin 4) < 1 by decide)
          (show (1 : Fin 4) < 3 by decide)) θ₃ :=
  readingMap_eq_of_inducesMove (C := E₁.reading h₁) (A := E₂.reading h₂) (B := E₃.reading h₃)
    hΦ hΦ'
    (withCycle_comm (isTriangleChainMap_of_triangleFacts h
      (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 2 by decide)) θ₁)
    (withCycle_comm (isTriangleChainMap_of_triangleFacts h
      (show (0 : Fin 4) < 2 by decide) (show (2 : Fin 4) < 3 by decide)) θ₂)
    (withCycle_comm (isTriangleChainMap_of_triangleFacts h
      (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 3 by decide)) θ₃)
    (triangleHomologyMap_comp h θ₁ θ₂ θ₃ hprod) hmove

end Quadruple

end FloerAnalysis.TwoHandle

end

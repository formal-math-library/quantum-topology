/-
The pairs of a quadruple as readings and the maps of its triples on the modules of the systems.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.Proofs.Readings
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.TopCycle
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.KnotFloer.SurgeryFormula.AnalyticOfData

/-!
# Two-handle maps from a quadruple

A pair of families of a multi-diagram with one basepoint that lie as an admissible diagram in a
based manifold, with a generic path, can be read in the systems, with the differential of the
pair.  So the triangle map of three families and a cycle of the last two is one linear map of
the modules of all structures.  It depends only on the class of the cycle, composes in a
quadruple, and exact sequences of hat homology give exact sequences of these maps.

## Main definitions

* `FloerAnalysis.TwoHandle.PairEmbedding`: a pair of families in a based manifold.
* `FloerAnalysis.TwoHandle.PairEmbedding.reading`: its reading.
* `FloerAnalysis.TwoHandle.twoHandleMap`: the map of a triple and a cycle on the modules.

## Main results

* `FloerAnalysis.TwoHandle.twoHandleMap_eq_of_homologous`: only the class of the cycle matters.
* `FloerAnalysis.TwoHandle.twoHandleMap_eq_of_isTopGenerator`: nor the representative of the
  top generator.
* `FloerAnalysis.TwoHandle.twoHandleMap_eq_of_homotopic`: nor the family over the triangle.
* `FloerAnalysis.TwoHandle.twoHandleMap_comp`: composites in a quadruple.
* `FloerAnalysis.TwoHandle.exact_twoHandleMap`: exact sequences.
-/

noncomputable section

open scoped Manifold ContDiff Polynomial TensorProduct DirectSum
open HeegaardFloer Set

namespace FloerAnalysis.TwoHandle

variable {Q : MultiDiagram 4} [Subsingleton (Fin Q.k)] {Δ : MultiAnalyticData Q} {m : Fin Q.k}

/-- A pair of families of a multi-diagram as an admissible diagram of a based manifold. -/
structure PairEmbedding (X : BasedThreeManifold) (Δ : MultiAnalyticData Q) (m : Fin Q.k)
    {i j : Fin 4} (h : i < j) where
  /-- The inclusion of the surface. -/
  inclusion : Q.Surface → X.carrier
  /-- The handlebody of the first family. -/
  lowerBody : Set X.carrier
  /-- The handlebody of the second family. -/
  upperBody : Set X.carrier
  /-- The families form a diagram of the manifold. -/
  isDiagram : IsComplexHeegaardDiagram X.orientation Q.d 1 lowerBody upperBody
    (fun k : Fin (Q.d + 1 - 1) => inclusion ∘ Q.curve i k)
    (fun k : Fin (Q.d + 1 - 1) => inclusion ∘ Q.curve j k) (fun _ => inclusion (Q.w m)) inclusion
  /-- No holomorphic sphere passes through a generator. -/
  sphere_eq_const : ∀ u v : ℂ → SymmetricProductSpace Q.Surface Q.d,
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin Q.d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin Q.d → ℂ) v →
    (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
    u 0 ∈ torus (range ∘ Q.curve i) ∩ torus (range ∘ Q.curve j) → ∀ z, u z = u 0
  /-- The basepoint is that of the manifold. -/
  inclusion_basepoint : inclusion (Q.w m) = X.basepoint
  /-- The pair is admissible. -/
  isAdmissible : Manifold3.IsAdmissibleDiagram (univ : Set Q.Surface) (Q.curve i) (Q.curve j)
    {Q.w m}

variable {X X' X'' : BasedThreeManifold} {i j l : Fin 4}

/-- The diagram with analytic data of an embedded pair. -/
abbrev PairEmbedding.diagram {h : i < j} (E : PairEmbedding X Δ m h) :
    AnalyticDiagram X.orientation :=
  KnotFloer.SurgeryFormula.analyticDiagramOfData E.isDiagram E.sphere_eq_const
    (Δ.pairData i j h.ne).exists_isNearlySymmetric (Δ.pairData i j h.ne).meetsEveryRegion
    ((Δ.pairData i j h.ne).w_mem m) (Δ.pairData i j h.ne).disjoint_closure

variable {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}

/-- **The reading of an embedded pair**, with the hat differential of the pair. -/
def PairEmbedding.reading {h : i < j} (E : PairEmbedding X Δ m h)
    (hJ : J i j ∈ GenericPaths E.diagram) : Reading X :=
  haveI : Finite E.diagram.Generator := (Q.pair i j h.ne).finite_generator
  haveI : Finite ↥(torus (range ∘ Q.curve i) ∩ torus (range ∘ Q.curve j)) :=
    (Q.pair i j h.ne).finite_generator
  { diagram := E.diagram
    path := J i j
    inclusion_basepoint := E.inclusion_basepoint
    isAdmissible := isAdmissibleFor_hat E.diagram
      ((KnotFloer.SurgeryFormula.isAdmissible_analyticDiagramOfData_iff E.isDiagram
        E.sphere_eq_const (Δ.pairData i j h.ne).exists_isNearlySymmetric
        (Δ.pairData i j h.ne).meetsEveryRegion ((Δ.pairData i j h.ne).w_mem m)
        (Δ.pairData i j h.ne).disjoint_closure).2 E.isAdmissible)
    mem_generic := hJ
    finite_generator := (Q.pair i j h.ne).finite_generator
    label := spinLabel E.diagram
    preimage_label := preimage_spinLabel E.diagram
    differential := pairDifferential Q J h
    isLabelled :=
      { neg := fun _ _ _ hn => if_pos hn
        label := (isLabelledDifferential_hat E.diagram (J i j)).label
        entries := fun x y => MinusTriangle.levelCount_zero (a := range ∘ Q.curve i)
          (b := range ∘ Q.curve j) Q.w m (J i j) x y } }

variable {hij : i < j} {hjl : j < l} {E : PairEmbedding X Δ m hij}
  {E' : PairEmbedding X' Δ m (hij.trans hjl)}
  (hJ : J i j ∈ GenericPaths E.diagram) (hJ' : J i l ∈ GenericPaths E'.diagram)
  {Φ : ∀ (s : X.SpinClass) (n n' : FloerVertex X Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ' : ∀ (s : X'.SpinClass) (n n' : FloerVertex X' Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  (hΦ : ∀ s, IsTransitiveSystem (Φ s)) (hΦ' : ∀ s, IsTransitiveSystem (Φ' s))
  (hf : IsTriangleChainMap Q J K hij hjl) (θ : LinearMap.ker (pairDifferential Q J hjl))

/-- **The two-handle map**: the triangle map of three families with a cycle of the last two, on
the modules of the systems of all structures. -/
def twoHandleMap :
    (⨁ s, compatibleFamilies (Φ s)) →ₗ[(ZMod 2)[X]] ⨁ s, compatibleFamilies (Φ' s) :=
  readingMap (A := E.reading hJ) (B := E'.reading hJ') hΦ hΦ' (withCycle_comm hf θ)

/-- **Only the class of the cycle matters.** -/
theorem twoHandleMap_eq_of_homologous {θ' : LinearMap.ker (pairDifferential Q J hjl)}
    (h : θ.1 - θ'.1 ∈ LinearMap.range (pairDifferential Q J hjl)) :
    twoHandleMap hJ hJ' hΦ hΦ' hf θ = twoHandleMap hJ hJ' hΦ hΦ' hf θ' :=
  readingMap_congr (A := E.reading hJ) (B := E'.reading hJ') hΦ hΦ' (withCycle_comm hf θ)
    (withCycle_comm hf θ') (cycleMap_eq_of_sub_mem_range hf h)

/-- **Nor do the structures over the triangle**: families whose triangle maps are homotopic give
one map. -/
theorem twoHandleMap_eq_of_homotopic
    {K' : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    (hf' : IsTriangleChainMap Q J K' hij hjl) {A : ∀ i j, Q.Generator i j → ℚ}
    (h : AreFilteredHomotopic ((Finsupp.basisSingleOne (R := ZMod 2)).tensorProduct
        (Finsupp.basisSingleOne (R := ZMod 2))) (tensorLevel (A i j) (A j l)) (A i l)
      (tensorDifferential (pairDifferential Q J hij) (pairDifferential Q J hjl))
      (pairDifferential Q J (hij.trans hjl)) (HS.tri Q K i j l) (HS.tri Q K' i j l)) :
    twoHandleMap hJ hJ' hΦ hΦ' hf θ = twoHandleMap hJ hJ' hΦ hΦ' hf' θ :=
  readingMap_congr (A := E.reading hJ) (B := E'.reading hJ') hΦ hΦ' (withCycle_comm hf θ)
    (withCycle_comm hf' θ)
    (let ⟨_, _, hH⟩ := h
    cycleMap_eq_of_homotopic hf hf' hH θ)

/-- **The map at the top generator** does not depend on the representative. -/
theorem twoHandleMap_eq_of_isTopGenerator [Finite (Q.Generator j l)]
    (hfin : FlavourLevels.IsSummable (fun x y : Q.Generator j l =>
      levelCount SymmetricProductSpace.mk (range ∘ Q.curve j) (range ∘ Q.curve l) (Q.w m) (J j l)
        x.1 y.1) (Iic (0 : ℤ)))
    {θ₀ θ₁ : Q.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (h₀ : IsTopGenerator (range ∘ Q.curve j) (range ∘ Q.curve l) (Q.w m) (J j l) θ₀)
    (h₁ : IsTopGenerator (range ∘ Q.curve j) (range ∘ Q.curve l) (Q.w m) (J j l) θ₁) :
    twoHandleMap hJ hJ' hΦ hΦ' hf ⟨topPart _ θ₁, topPart_mem_ker hfin h₁⟩ =
      twoHandleMap hJ hJ' hΦ hΦ' hf ⟨topPart _ θ₀, topPart_mem_ker hfin h₀⟩ :=
  twoHandleMap_eq_of_homologous hJ hJ' hΦ hΦ' hf _ (topPart_sub_mem_range hfin h₀ h₁)

section Quadruple

variable {E₁ : PairEmbedding X Δ m (show (0 : Fin 4) < 1 by decide)}
  {E₂ : PairEmbedding X' Δ m (show (0 : Fin 4) < 2 by decide)}
  {E₃ : PairEmbedding X'' Δ m (show (0 : Fin 4) < 3 by decide)}
  (h₁ : J 0 1 ∈ GenericPaths E₁.diagram) (h₂ : J 0 2 ∈ GenericPaths E₂.diagram)
  (h₃ : J 0 3 ∈ GenericPaths E₃.diagram)
  {Φ'' : ∀ (s : X''.SpinClass) (n n' : FloerVertex X'' Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  (hΦ'' : ∀ s, IsTransitiveSystem (Φ'' s)) (h : HS.TriangleFacts Q ∅ J K)
  (θ₁ : LinearMap.ker (pairDifferential Q J (show (1 : Fin 4) < 2 by decide)))
  (θ₂ : LinearMap.ker (pairDifferential Q J (show (2 : Fin 4) < 3 by decide)))

/-- **The composite of the maps of two triples of a quadruple** is that of the third one, for a
cycle homologous to the product of their cycles. -/
theorem twoHandleMap_comp
    (θ₃ : LinearMap.ker (pairDifferential Q J (show (1 : Fin 4) < 3 by decide)))
    (hprod : HS.tri Q K 1 2 3 (θ₁.1 ⊗ₜ θ₂.1) - θ₃.1 ∈
      LinearMap.range (pairDifferential Q J (show (1 : Fin 4) < 3 by decide))) :
    twoHandleMap h₂ h₃ hΦ' hΦ'' (isTriangleChainMap_of_triangleFacts h _ _) θ₂ ∘ₗ
        twoHandleMap h₁ h₂ hΦ hΦ' (isTriangleChainMap_of_triangleFacts h _ _) θ₁ =
      twoHandleMap h₁ h₃ hΦ hΦ''
        (isTriangleChainMap_of_triangleFacts h (show (0 : Fin 4) < 1 by decide)
          (show (1 : Fin 4) < 3 by decide)) θ₃ :=
  readingMap_comp (A := E₁.reading h₁) (B := E₂.reading h₂) (C := E₃.reading h₃) hΦ hΦ' hΦ''
    (withCycle_comm (isTriangleChainMap_of_triangleFacts h
      (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 2 by decide)) θ₁)
    (withCycle_comm (isTriangleChainMap_of_triangleFacts h
      (show (0 : Fin 4) < 2 by decide) (show (2 : Fin 4) < 3 by decide)) θ₂)
    (withCycle_comm (isTriangleChainMap_of_triangleFacts h
      (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 3 by decide)) θ₃)
    (triangleHomologyMap_comp h θ₁ θ₂ θ₃ hprod)

/-- **Exact sequences** of hat homology give exact sequences of the two-handle maps. -/
theorem exact_twoHandleMap
    (hex : Function.Exact (quadrupleMap h (show (0 : Fin 4) < 1 by decide) _ θ₁)
      (quadrupleMap h (show (0 : Fin 4) < 2 by decide) _ θ₂)) :
    Function.Exact
      (twoHandleMap h₁ h₂ hΦ hΦ' (isTriangleChainMap_of_triangleFacts h _ _) θ₁)
      (twoHandleMap h₂ h₃ hΦ' hΦ'' (isTriangleChainMap_of_triangleFacts h _ _) θ₂) :=
  exact_readingMap (A := E₁.reading h₁) (B := E₂.reading h₂) (C := E₃.reading h₃) hΦ hΦ' hΦ''
    (withCycle_comm (isTriangleChainMap_of_triangleFacts h
      (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 2 by decide)) θ₁)
    (withCycle_comm (isTriangleChainMap_of_triangleFacts h
      (show (0 : Fin 4) < 2 by decide) (show (2 : Fin 4) < 3 by decide)) θ₂)
    hex

end Quadruple

end FloerAnalysis.TwoHandle

end

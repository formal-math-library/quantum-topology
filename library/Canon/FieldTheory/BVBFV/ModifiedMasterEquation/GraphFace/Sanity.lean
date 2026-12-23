/-
Tests for the hidden faces of Feynman graphs.
-/
import Canon.FieldTheory.BVBFV.FeynmanGraph.Sanity
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.GraphFace
import Canon.Lemmas.FieldTheory.BVBFV.LawfulInteraction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Totals
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Failure
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairFaces
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Cancellation
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Classes
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.OneEdge
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Stokes

/-!
# Tests for Feynman diagrams and their faces

* With the fields `B A` at each vertex the diagrams without leaves are the conjugacy classes of
  permutations without fixed points.
* Boundary vertices are not numbered, and edges have directions.
* On a closed manifold the faces of a graph contribute the integrals of the differentials of its
  forms, one for each way to place the residual fields.
* On the interval a graph with two vertices has a face where they meet, which does not vanish.
* In BF theory the hidden faces of every graph vanish, for every Lie algebra and gauge fixing.
* The faces of two vertices cancel by the classical master equation unless `d = 1`, or `d = 3` and
  the theory is not unimodular; they do not for a theory on the interval without hidden faces.
-/

namespace BVBFV.FeynmanGraph

open Supplements Supplements.FeynmanDiagram
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- **The diagrams with the fields `B A` at each vertex** and no leaves are the conjugacy classes of
permutations without fixed points. -/
theorem sameDiagram_ofDerangement {k : ℕ} (σ τ : derangements (Fin k)) :
    (ofDerangement (n := n) (M := M) σ).1.SameDiagram (ofDerangement τ).1 ↔
      IsConj (σ : Equiv.Perm (Fin k)) τ := by
  rw [isConj_iff]
  constructor
  · rintro ⟨v, b, f, hv, hl, hp⟩
    have hf : ∀ x c, f (half x c) = half (v x) c := fun x c => by
      obtain ⟨y, d, hy⟩ := exists_half (f (half x c))
      have h1 := hv (half x c)
      have h2 := hl (half x c)
      rw [hy] at h1 h2 ⊢
      obtain rfl : y = v x := Sum.inl.inj h1
      have h3 : d = c := by
        cases c <;> cases d <;> first | rfl | exact Bool.noConfusion h2
      rw [h3]
    refine ⟨v, Equiv.ext fun x => ?_⟩
    have h := hp (half (v.symm x) true)
    rw [hf, v.apply_symm_apply] at h
    have h1 : some (half (τ.1 x) false) = (some (half (σ.1 (v.symm x)) false)).map f := h
    rw [Option.map_some, hf] at h1
    exact (half_injective (Option.some.inj h1)).1.symm
  · rintro ⟨c, hc⟩
    have hc1 : ∀ x, τ.1 (c x) = c (σ.1 x) := fun x => by simp [← hc]
    have hc2 : ∀ x, τ.1.symm (c x) = c (σ.1.symm x) := fun x => by
      rw [Equiv.symm_apply_eq, hc1, Equiv.apply_symm_apply]
    refine ⟨c, 1, (Equiv.sigmaCongr c fun _ => Equiv.refl (Fin 2)).sumCongr (Equiv.refl _),
      fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> obtain ⟨x, d, rfl⟩ := exists_half h
    · rfl
    · rfl
    · cases d
      · exact congrArg (fun y => some (half y true)) (hc2 x)
      · exact congrArg (fun y => some (half y false)) (hc1 x)

/-- **The boundary vertices are not numbered**: an edge to one of two fields `𝔸` and an edge to the
other are one diagram. -/
theorem sameDiagram_oneEdge :
    (oneEdge (n := n) (M := M) true 0).SameDiagram (oneEdge true 1) := by
  let f : HalfEdge (pairTheory n M) (fun _ : Fin 1 => ()) (twoEnds true) ≃
      HalfEdge (pairTheory n M) (fun _ : Fin 1 => ()) (twoEnds true) :=
    (Equiv.refl _).sumCongr (Equiv.sigmaCongr (Equiv.swap 0 1) fun b =>
      finCongr (by fin_cases b <;> rfl))
  have hf : ∀ b, f (endHalf b) = endHalf (Equiv.swap 0 1 b) := fun b => by fin_cases b <;> rfl
  refine ⟨1, Equiv.swap 0 1, f, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    obtain ⟨p, rfl⟩ | ⟨b, rfl⟩ := bulkHalf_or_endHalf h
  · rfl
  · exact congrArg HalfEdge.vertex (hf b)
  · rfl
  · refine (congrArg (·.field.isLeft) (hf b)).trans ?_
    fin_cases b <;> rfl
  · refine (partner_bulkHalf _ p).trans ?_
    rw [partner_bulkHalf]
    fin_cases p
    · rfl
    · exact congrArg some (hf 0).symm
  · rw [hf, partner_endHalf, partner_endHalf]
    fin_cases b <;> rfl

/-- **Edges have directions**: an edge from the bulk vertex to a field `𝔸` and an edge from a field
`𝔹` to the bulk vertex are different diagrams. -/
theorem not_sameDiagram_oneEdge :
    ¬ (oneEdge (n := n) (M := M) false 0).SameDiagram (oneEdge false 1) := by
  rintro ⟨v, b, f, hv, hl, hp⟩
  have hf : f (bulkHalf 1) = bulkHalf 1 := by
    obtain ⟨p, h⟩ | ⟨b, h⟩ := bulkHalf_or_endHalf (f (bulkHalf 1))
    · have h1 := hl (bulkHalf 1)
      rw [h] at h1 ⊢
      fin_cases p
      · exact Bool.noConfusion h1
      · rfl
    · have h1 := hv (bulkHalf 1)
      rw [h] at h1
      exact (Sum.inr_ne_inl h1).elim
  have h := hp (bulkHalf 1)
  rw [hf, partner_bulkHalf, partner_bulkHalf] at h
  simp [fitting] at h

end BVBFV.FeynmanGraph

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV _root_.BVBFV.FeynmanGraph Finset QuantisationTheory.BVBFV
open scoped Manifold ContDiff

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type}
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k : ℕ} {l : List (W.fields ι).Point}

/-- **Stokes' theorem**: on a closed manifold the faces of a graph contribute the integrals of the
differentials of its forms, one for each way to place the residual fields. -/
theorem bulkFaces_true [IsEmpty P.N] (Γ : FeynmanGraph V k (boundaryWord l)) {q : ℕ}
    {η : Γ.Decoration → (Fin k → P.M) → (Fin (boundaryVertices l).length → P.N) →
      ConfigurationVector n k (boundaryVertices l).length [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ∀ δ x y, W.graphForm Γ δ x y = ⟨q, η δ x y⟩)
    (hN : q + 1 = k * (n + 1) + (boundaryVertices l).length * n) :
    W.bulkFaces Γ (fun _ => True) =
      ∑ δ, configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
        (configurationDifferential (η δ) x y (w ∘ Fin.cast hN) : ℂ) := by
  refine sum_congr rfl fun δ _ => ?_
  rw [filter_true_of_mem fun _ _ => trivial]
  exact W.sum_faceIntegral_graphForm δ (hη δ) hN

/-- Where fewer than two vertices come together there is no face. -/
theorem bulkFaces_eq_zero (Γ : FeynmanGraph V k (boundaryWord l)) {p : ℕ → Prop} [DecidablePred p]
    (hp : ∀ c, p c → 2 ≤ c → k < c) : W.bulkFaces Γ p = 0 := by
  refine sum_eq_zero fun δ _ => sum_eq_zero fun s hs => dif_neg fun h => ?_
  have h1 := hp _ (mem_filter.1 hs).2 h
  have h2 := card_le_univ s
  rw [Fintype.card_fin] at h2
  omega

/-- The interior faces in the master equation of graphs with two vertices vanish if the faces where
the two vertices meet cancel. -/
theorem interiorFaceSum_eq_zero_of_bulkFaces (V : BFLikeTheory n P.M (1 : ι → ℤ))
    (l : List (W.fields ι).Point)
    (h : ∀ e, ∑ Γ : FeynmanGraph V 2 (boundaryWord l) with Γ.edges.length = e,
      W.bulkFaces Γ (· = 2) = 0) :
    interiorFaceSum V.toInteraction (G := W.gaugeData) 2 l = 0 := by
  have h2 := fun e : ℕ => W.sum_graphFaceValue_eq_zero (V := V) (l := l) (k := 2) (e := e)
    (p := (· = 2)) (fun _ h => h.ge) (h e)
  have h3 := fun e : ℕ => W.sum_graphFaceValue_eq_zero (V := V) (l := l) (k := 2) (e := e)
    (p := (2 < ·)) (fun _ h => h.le) (sum_eq_zero fun Γ _ => W.bulkFaces_eq_zero Γ fun _ h _ => h)
  exact interiorFaceSum_eq_zero_of_totals h2 h3

/-- **Two vertices meet**: a graph on the interval with two vertices and a triple edge has a face,
which does not vanish. -/
theorem exists_bulkFaces_ne_zero : ∃ (P : PolarisedManifold 0) (W : ResidualSpace P)
    (V : BFLikeTheory 0 P.M (1 : Fin 6 → ℤ)) (l : List (W.fields (Fin 6)).Point)
    (Γ : FeynmanGraph V 2 (boundaryWord l)), W.bulkFaces Γ (· = 2) ≠ 0 := by
  obtain ⟨V, hV⟩ := TwoVertexNeeded.interaction.exists_toInteraction_eq
    TwoVertexNeeded.satisfiesCME_interaction
  by_contra! h
  have h0 := fun l => (ResidualSpace.ofBases
    TwoVertexNeeded.coordinates).interiorFaceSum_eq_zero_of_bulkFaces V l fun _ =>
      sum_eq_zero fun Γ _ => h _ _ _ _ Γ
  rw [hV] at h0
  exact TwoVertexNeeded.interiorFaceSum_ends_ne_zero (h0 _)

/-- **In BF theory the hidden faces vanish** for every Feynman graph, for every Lie algebra and
every gauge fixing. -/
theorem facesVanish_bf [Fintype ι] [DecidableEq ι] {gf : GaugeFixing P} (c : ResidualBases gf)
    {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤) :
    (ofBases c).FacesVanish (BFLikeTheory.bf n P.M b) (2 < ·) := fun _ _ =>
  (ofBases c).sum_bulkFaces_eq_zero
    (QuantisationTheory.BVBFV.hiddenFacesVanishBeyondTwo_bf c b)

/-- **The faces of two vertices cancel** by the classical master equation, as the source says,
unless `d = 1`, or `d = 3` and the theory is not unimodular. -/
theorem facesCancel_two_of_dimension [Fintype ι] [DecidableEq ι] {gf : GaugeFixing P}
    (c : ResidualBases gf) (V : BFLikeTheory n P.M (1 : ι → ℤ)) (h0 : n ≠ 0)
    (h2 : n = 2 → V.IsUnimodular) : (ofBases c).FacesCancel V (· = 2) := by
  refine (ofBases c).facesCancel_two ?_
  have hcme := V.satisfiesCME_toInteraction
  by_cases h4 : 4 ≤ n
  · exact QuantisationTheory.BVBFV.twoVertexFacesVanish_gaugeData_of_four_le h4 c hcme
  · refine QuantisationTheory.BVBFV.twoVertexFacesVanish_gaugeData (Nat.one_le_iff_ne_zero.2 h0) c
      hcme fun he => V.isUnimodular_toInteraction.2 (h2 ?_)
    obtain ⟨k, rfl⟩ := he
    omega

/-- **The faces of two vertices are no hidden faces**: a theory on the interval has no hidden faces,
and the faces of its graphs with two vertices do not add up to zero. -/
theorem exists_facesVanish_sum_ne_zero : ∃ (P : PolarisedManifold 0) (W : ResidualSpace P)
    (V : BFLikeTheory 0 P.M (1 : Fin 6 → ℤ)), W.FacesVanish V (2 < ·) ∧
      ∃ (e : ℕ) (l : List (W.fields (Fin 6)).Point),
        ∑ Γ : FeynmanGraph V 2 (boundaryWord l) with Γ.edges.length = e,
          W.bulkFaces Γ (· = 2) ≠ 0 := by
  obtain ⟨V, hV⟩ := TwoVertexNeeded.interaction.exists_toInteraction_eq
    TwoVertexNeeded.satisfiesCME_interaction
  refine ⟨_, .ofBases TwoVertexNeeded.coordinates, V, fun _ _ => sum_bulkFaces_eq_zero _ ?_, ?_⟩
  · rw [hV]
    exact hiddenFacesVanishBeyondTwo_of_integral fun j x hx τ Q _ q v =>
      TwoVertexNeeded.hiddenFaceIntegral_succ_eq_zero TwoVertexNeeded.coeffAt_congr τ Q hx v
  · by_contra! h
    have h0 := fun l => (ResidualSpace.ofBases
      TwoVertexNeeded.coordinates).interiorFaceSum_eq_zero_of_bulkFaces V l fun e => h e l
    rw [hV] at h0
    exact TwoVertexNeeded.interiorFaceSum_ends_ne_zero (h0 _)

/-- **Hidden faces and those of two vertices are two conditions**: a theory on the interval has no
hidden faces, and its faces of two vertices do not cancel. -/
theorem exists_facesVanish_not_facesCancel : ∃ (P : PolarisedManifold 0) (W : ResidualSpace P)
    (V : BFLikeTheory 0 P.M (1 : Fin 6 → ℤ)), W.FacesVanish V (2 < ·) ∧
      ¬ W.FacesCancel V (· = 2) :=
  let ⟨P, W, V, h, e, l, h'⟩ := exists_facesVanish_sum_ne_zero
  ⟨P, W, V, h, fun H => h' (H 2 e l)⟩

/-- **Faces need not vanish**: those of two vertices do not for some theory on the interval. -/
theorem exists_not_facesVanish : ∃ (P : PolarisedManifold 0) (W : ResidualSpace P)
    (V : BFLikeTheory 0 P.M (1 : Fin 6 → ℤ)), ¬ W.FacesVanish V (· = 2) :=
  let ⟨P, W, V, _, h⟩ := exists_facesVanish_not_facesCancel
  ⟨P, W, V, fun H => h H.facesCancel⟩

end FieldTheoryResults.BVBFV.ResidualSpace

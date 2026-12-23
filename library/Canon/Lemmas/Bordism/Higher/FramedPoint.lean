import Canon.Bordism.Higher.FramedPoint

/-!
# Lemmas on structured boxes and the point

The graph of the structure of a box, of the point with the structure of a frame and of the
framed point.

## Main results

* `HigherBord.StrSimplex.mem_graphInf_box`: the graph of a structured box.
* `HigherBord.PBordStrGamma.mem_point_graph`: the graph of the structure of the point given by a
  frame.
* `HigherBord.PBordFrGamma.mem_point_graph`: the graph of the framing of the point.
-/

open CategoryTheory Bundle

namespace HigherBord

section Box

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The graph of a structured box: over each point of the family of boxes, placed at the origin
of `ℝ^∞`, every vector of `ℝ^n` is a vertical tangent vector, and the structure sends it to its
image under `g` in the fibre over `x`. -/
theorem StrSimplex.mem_graphInf_box {n l : ℕ} {k : Fin n → ℕ}
    (I : ∀ i : Fin n, IntSimplex (k i) l) (x : X) (g : (Fin n → ℝ) ≃ₗ[ℝ] E x)
    (z : GraphInf F E n l) :
    z ∈ (StrSimplex.box I x g : StrSimplex F E 0 n n k l).graphInf ↔
      z.1.1.1 = 0 ∧ z.1.1.2 ∈ boxFamily I ∧ z.1.2.1 = 0 ∧ z.2 = ⟨x, g z.1.2.2⟩ := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨?_, q.2.1, ?_, rfl⟩
    · funext i
      simp [Total.toInf, extendZero]
    · funext i
      simp [extendZero]
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨⟨⟨v, t, s⟩, ⟨u, w⟩⟩, e⟩ := z
    dsimp only at h1 h2 h3 h4
    subst h1 h3 h4
    have hx : ((fun i : Fin 0 => i.elim0, t, s) : Total 0 n l) ∈
        (StrSimplex.box I x g : StrSimplex F E 0 n n k l).M := h2
    refine ⟨⟨((fun i => i.elim0, t, s), (fun i => i.elim0, w)), hx, ?_⟩, ?_⟩
    · show _ ∈ verticalSpace (Prod.snd ⁻¹' boxFamily I) _
      rw [verticalSpace_box I _ h2]
      trivial
    · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
      · funext i
        simp [Total.toInf, extendZero]
      · funext i
        simp [extendZero]

/-- Restricting the parameter of a structured box restricts its intervals. -/
theorem StrSimplex.preimage_graphInf_box {n l m : ℕ} {k : Fin n → ℕ}
    (f : Fin (m + 1) → Fin (l + 1)) (J : ∀ i : Fin n, IntSimplex (k i) l) (x : X)
    (g : (Fin n → ℝ) ≃ₗ[ℝ] E x) :
    GraphInf.map f ⁻¹' (StrSimplex.box J x g : StrSimplex F E 0 n n k l).graphInf =
      (StrSimplex.box (fun i => (J i).spatial f) x g : StrSimplex F E 0 n n k m).graphInf := by
  ext z
  rw [Set.mem_preimage, StrSimplex.mem_graphInf_box, StrSimplex.mem_graphInf_box]
  rfl

end Box

/-- The graph of the structure of the point given by a frame `b` over `x`: over each point of
the open unit cube, placed at the origin of `ℝ^∞`, every vector `w` of `ℝ^n` is a tangent
vector, and the structure sends it to the combination of the vectors of the frame with the
coordinates of `w` as coefficients. -/
theorem PBordStrGamma.mem_point_graph {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) E n 0) :
    z ∈ (PBordStrGamma.point x b).1.2 0 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨x, ∑ i, z.1.2.2 i • b i⟩ := by
  refine (StrSimplex.mem_graphInf_box _ _ _ z).trans ?_
  have h : ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans b.repr.symm.toLinearEquiv)
      z.1.2.2 = ∑ i, z.1.2.2 i • b i := by
    show b.repr.symm (WithLp.toLp 2 z.1.2.2) = _
    rw [← OrthonormalBasis.sum_repr_symm]
  rw [h]
  rfl

/-- The graph of the framing of the point: over each point of the open unit cube, placed at the
origin of `ℝ^∞`, every vector `w` of `ℝ^n` is a tangent vector, and the framing sends it to `w`
itself. -/
theorem PBordFrGamma.mem_point_graph (n : ℕ)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n 0) :
    z ∈ (PBordFrGamma.point n).1.2 0 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩ :=
  StrSimplex.mem_graphInf_box _ _ _ z

end HigherBord

import Canon.Bridge.Proofs.Export.Skein.TopCoefficient.Trace
import Canon.Bridge.Proofs.Export.Skein.TraceTorus
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ReducedSpanning
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.Trace
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.GluingIndependence
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.CornerGeneration
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.SurfaceTrace

/-!
# Tops of traces of transverse diagrams

For a triangulation and a labelling with the same sides, the quantum trace gives a ring
homomorphism of the skein algebra of a marked surface to the Chekhov–Fock algebra of the
labelling.  A diagram transverse to the edges whose loops meet the edges and which turns back
across no side is in normal position after a change of heights, so its value is topped by its
crossing numbers, with coefficient one if it crosses no boundary edge twice.

## Main results

* `Export.exists_markedTraceTops`.
-/

noncomputable section

open Canon Canon.Skein
open scoped Manifold ContDiff

namespace Export

/-- The crossing numbers of a diagram with a colouring are the edge sums of the colouring. -/
theorem crossingCount_eq_edgeSum {S : Canon.MarkedSurface} {T : Canon.IdealTriangulation S}
    {α : Canon.Skein.Tangle S.punctured} {c : Fin T.numFaces × Fin 3 → ℕ}
    (h : T.IsNormalWithColour α c) :
    (fun e => (T.crossingCount α e : ℤ)) = T.gluing.edgeSum fun k => (c k : ℤ) :=
  funext fun e => by
    obtain ⟨a, rfl⟩ := T.gluing.exists_side_eq e
    rw [Canon.TriangleGluing.edgeSum_side h.isCornerData a, h.crossingCount_side a]
    rfl

/-- A change of heights keeps the numbers of crossings with the edges. -/
theorem crossingCount_heights {S : Canon.MarkedSurface} (T : Canon.IdealTriangulation S)
    {α : Canon.Skein.Tangle S.punctured} (H : α.Heights) (hv : α.IsVertical) :
    T.crossingCount (H.tangle hv) = T.crossingCount α := by
  funext e
  have h : Prod.fst '' (H.tangle hv).image = Prod.fst '' α.image := by
    rw [← Canon.Skein.Tangle.range_shadow, ← Canon.Skein.Tangle.range_shadow]
    exact congrArg Set.range (funext fun w => by rcases w with ⟨i, t⟩ | ⟨i, t⟩ <;> rfl)
  show ((fun z : S.punctured × ℝ => (z.1 : S.carrier)) '' _ ∩ _).ncard = _
  rw [← Set.image_image (fun x : S.punctured => (x : S.carrier)) Prod.fst, h, Set.image_image]
  rfl

/-- A trace of the skein algebra of a marked surface with the tops of transverse diagrams that
turn back across no side, read on a labelling of the sides, the top coefficient being one for
diagrams that cross no boundary edge twice. -/
theorem exists_markedTraceTops {S : Canon.MarkedSurface} (T : Canon.IdealTriangulation S)
    {E F : Type*} [Fintype F] {side : F → Fin 3 → E} (eE : Fin T.numEdges ≃ E)
    (eF : Fin T.numFaces ≃ F) (hside : ∀ f k, eE (T.side f k) = side (eF f) k)
    {R K : Type*} [CommRing R] [Field K] (w : Kˣ) (A : Rˣ) (φ : R →+* K)
    (hw : w ^ (-2 : ℤ) = Units.map (φ : R →* K) A) :
    ∃ f : S.MarkedSkeinAlgebra R A →+* Skein.ChekhovFock K w side,
      (∀ (r : R) x, f (r • x) = φ r • f x) ∧
      ∀ (α : Canon.Skein.StatedTangle S.punctured) (h : S.IsLink α),
        α.IsEmbeddedDiagram → T.IsTransverseTangle α.toTangle →
        (∀ l, ∃ t, α.toTangle.strandShadow (.inl l) t ∈ T.skeleton) →
        (∀ c a b p z, ¬ T.IsBackPiece α.toTangle c a b p z) →
          let n : E → ℤ := fun e => (T.crossingCount α.toTangle (eE.symm e) : ℤ)
          (∃ z : ℤ, (Skein.QuantumTorus.basis w (Surface.edgeForm side)).repr
              (f (Canon.MarkedSurface.MarkedSkeinAlgebra.mk R A α h)) n = ((w ^ z : Kˣ) : K)) ∧
            ((∀ i, T.gluing.IsBoundaryEdge i → n (eE i) ≤ 1) →
              (Skein.QuantumTorus.basis w (Surface.edgeForm side)).repr
                (f (Canon.MarkedSurface.MarkedSkeinAlgebra.mk R A α h)) n = 1) ∧
            ∀ y, (Skein.QuantumTorus.basis w (Surface.edgeForm side)).repr
              (f (Canon.MarkedSurface.MarkedSkeinAlgebra.mk R A α h)) y ≠ 0 → y ≤ n := by
  obtain ⟨g, hg⟩ := @Canon.QuantumTrace.exists_isQuantumTrace _ K _ w T
  obtain ⟨f₀, hsmul, hf₀⟩ := Canon.MarkedSurface.exists_toChekhovFock T φ hw g
  obtain ⟨θ, -, hθ⟩ := exists_chekhovFockMap (R := K) T.gluing eE eF hside w
  refine ⟨θ.toRingHom.comp f₀, fun r x => ?_, fun α h hd ht hl hback => ?_⟩
  · show θ (f₀ (r • x)) = φ r • θ (f₀ x)
    rw [hsmul, map_smul]
  obtain ⟨H, -, β, hn⟩ := Canon.SurfaceGluing.exists_isNormal_of_forall_not_isBackPiece
    T.isIdealTriangle_faceGluing T.isCompatible_faceGluing ht hd hl hback
  obtain ⟨c, hc⟩ :=
    hn.exists_isNormalWithColour T.isIdealTriangle_faceGluing T.isCompatible_faceGluing
  have hiso := Canon.Skein.Tangle.Heights.isIsotopic α H hd.isVertical
  let α' : Canon.Skein.StatedTangle S.punctured := ⟨H.tangle hd.isVertical, α.state⟩
  have h' : S.IsLink α' := h.of_isIsotopic hiso
  intro n
  rw [Canon.MarkedSurface.MarkedSkeinAlgebra.mk_eq_of_isIsotopic h h' hiso]
  have hn' : n ∘ eE = T.gluing.edgeSum fun k => (c k : ℤ) := by
    rw [← crossingCount_eq_edgeSum hc]
    funext e
    show (T.crossingCount α.toTangle (eE.symm (eE e)) : ℤ) = (T.crossingCount α'.toTangle e : ℤ)
    rw [Equiv.symm_apply_apply, crossingCount_heights T H hd.isVertical]
  obtain ⟨⟨z, hz⟩, hle⟩ := hg.repr_edgeSum_of_plus
    (fun _ hP U h hh γ =>
      Canon.IdealTriangulation.exists_value_eq_smul_monomial_endEdge hP U h hh γ) h'.1 hc
  refine ⟨⟨z, ?_⟩, fun h₁ => ?_, fun y hy => ?_⟩
  · show (Skein.QuantumTorus.basis w (Surface.edgeForm side)).repr (θ (f₀ _)) n = _
    rw [hθ, hn', hf₀]
    exact hz
  · show (Skein.QuantumTorus.basis w (Surface.edgeForm side)).repr (θ (f₀ _)) n = _
    rw [hθ, hn', hf₀]
    refine hg.repr_edgeSum_eq_one_of_plus
      (fun _ hP U h hh γ =>
        Canon.IdealTriangulation.exists_value_eq_smul_monomial_endEdge hP U h hh γ) h'.1 hc
      fun l hl => ?_
    have hle₁ : n (eE (T.gluing.side l.1 l.2)) ≤ 1 := h₁ _ hl
    have e := congrFun hn' (T.gluing.side l.1 l.2)
    rw [Canon.TriangleGluing.edgeSum_side hc.isCornerData l] at e
    simp only [Function.comp_apply, Canon.TriangleGluing.sideCount] at e ⊢
    omega
  · change (Skein.QuantumTorus.basis w (Surface.edgeForm side)).repr (θ (f₀ _)) y ≠ 0 at hy
    rw [hθ, hf₀] at hy
    intro e
    have := hle _ hy (eE.symm e)
    rw [← hn'] at this
    simpa using this

end Export

end

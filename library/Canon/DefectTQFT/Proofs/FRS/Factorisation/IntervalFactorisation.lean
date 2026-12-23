/-
The factorisation along an interval from the fillings that show its picture in one column.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluedValues
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalIdentity
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.Pairing

/-!
# The factorisation along an interval

Suppose that a filling of the construction and, for every pair of boundary fields, a filling with
the glued value of these fields are seen in `X × ℝ` as one rest and, in one embedded column,
drawings with the values of the edge, respectively of the handle with these fields.  Then the
sum of the glued values over dual bases, weighted with the dimensions, is a correlator.

## Main results

* `DefectTQFT.FRS.IsBoundaryPairing.eq_discPairing`: the two-point function on the disc is the
  pairing of the loops.
* `DefectTQFT.FRS.isCorrelator_sum_intervalGluing_of_fillings`: the factorisation.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj RibbonGraphB DGGPR DGGPR.Spanning Set
open DefectTQFT.RT (drawingColumn)
open DefectTQFT.FrobeniusNetwork (coaction pairing discPairing)
open scoped Manifold ContDiff

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A]
  {Z : RTTheory k θ d}

/-- The two-point function on the disc is the pairing of the loops. -/
theorem IsBoundaryPairing.eq_discPairing [TensorCat.IsLocallyFinite k C]
    (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
    (hW : ∀ (W : WorldSheet k A) (Wd : Double W), ∃! x, IsCorrelator Z Wd x) {M N : Mod C A}
    {U U' : C} [Simple U] {e : U ≅ U'ᘁ}
    {P : boundaryFields k M N U →ₗ[k] boundaryFields k N M U' →ₗ[k] k}
    (h : IsBoundaryPairing Z e P) : P = discPairing k θ M N e := by
  refine LinearMap.ext fun ψ => LinearMap.ext fun ψ' => ?_
  obtain ⟨⟨i, v, w, hx, hne⟩, hall⟩ := h ψ ψ'
  have hv := hall i v w hx
  obtain ⟨T, D, v', coord, B, hc, hco, hB, he⟩ := hx
  cases he
  exact smul_left_injective k hne
    (hv.symm.trans (T.correlator_eq_discPairing_smul Z hθ hd hW e hc hco hB))

/-- **The factorisation along an interval from its fillings.** -/
theorem isCorrelator_sum_intervalGluing_of_fillings [TensorCat.IsLocallyFinite k C]
    (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ)
    (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    {I : Type} [Fintype I] (U : I → C) (bar : I → I) (e : ∀ i, U i ≅ ((U (bar i))ᘁ : C))
    [∀ i, Simple (U i)] (huniq : ∀ S : C, Simple S → ∃! i, Nonempty (S ≅ U i))
    {X : WorldSheet k A} {Xd : Double X} {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A}
    (hZ : ∀ (W : WorldSheet k A) (Wd : Double W), ∃! x, IsCorrelator Z Wd x)
    {P : ∀ i, boundaryFields k M N (U i) →ₗ[k] boundaryFields k N M (U (bar i)) →ₗ[k] k}
    (hP : ∀ i, IsBoundaryPairing Z (e i) (P i))
    {G : ∀ i, boundaryFields k M N (U i) →ₗ[k] boundaryFields k N M (U (bar i)) →ₗ[k]
      Z.obj Xd.surface}
    (hG : ∀ i ψ ψ' w, w = G i ψ ψ' ↔ IsIntervalValue Z Xd f r (e i) ψ ψ' w)
    {n : I → ℕ} (b : ∀ i, Module.Basis (Fin (n i)) k (boundaryFields k M N (U i)))
    (b' : ∀ i, Module.Basis (Fin (n i)) k (boundaryFields k N M (U (bar i))))
    (hb : ∀ i α β, P i (b i α) (b' i β) = (Pi.single α 1 : _ → k) β)
    {Φ : ℝ × ℝ × ℝ → X.carrier × ℝ} {U₀ : Set (ℝ × ℝ × ℝ)} (hΦ : IsSpaceMap Xd Φ U₀)
    {R : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → X.carrier × ℝ) × Arrow C)}
    (hR₁ : ∀ z ∈ R.1, z.1 ∉ Φ '' columnSlab) (hR₂ : ∀ w ∈ R.2, ∀ q, w.1 q ∉ Φ '' column)
    {T₀ : Diagram (stripEnds M.X N.X) (stripEnds M.X N.X)}
    (hT₀ : ∀ c, ∀ q ∈ unitSquare, (T₀.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (T₀.plaque c) q (0, 1) = (0, 0, s))
    (hval₀ : T₀.presentedVal hθ.1.2 (isCentred_stripEnds M.X N.X) (isCentred_stripEnds M.X N.X) =
      (edgeDrawing (coaction A M.X) (coaction A N.X) (pairing A)).presentedVal hθ.1.2
        (isCentred_stripEnds M.X N.X) (isCentred_stripEnds M.X N.X))
    {W₀ : DecoratedCobordism DecoratedSurface.empty Xd.surface} (hW₀ : IsFRSCobordism Xd W₀)
    (hfig₀ : ∃ j, Xd.IsConnectingManifold W₀.toBordismB j ∧
      readFigure j W₀.graph.figure = R ⊔ Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
        (drawingColumn (stripEnds M.X N.X) (stripEnds M.X N.X) T₀.figure))
    (hW : ∀ i ψ ψ', ∃ T : Diagram (stripEnds M.X N.X) (stripEnds M.X N.X),
      (∀ c, ∀ q ∈ unitSquare, (T.plaque c q).1 = 1 / 2 ∧
        ∃ s : ℝ, 0 < s ∧ fderiv ℝ (T.plaque c) q (0, 1) = (0, 0, s)) ∧
      T.presentedVal hθ.1.2 (isCentred_stripEnds M.X N.X) (isCentred_stripEnds M.X N.X) =
        (handleDrawing ψ'.1 ((TensorCat.ribbonScalarDim k θ (U i))⁻¹ • (e i).inv)
          ψ.1).presentedVal hθ.1.2 (isCentred_stripEnds M.X N.X) (isCentred_stripEnds M.X N.X) ∧
      ∃ W : DecoratedCobordism DecoratedSurface.empty Xd.surface, W.weight = 0 ∧
        (∃ j, Xd.IsConnectingManifold W.toBordismB j ∧
          readFigure j W.graph.figure = R ⊔ Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
            (drawingColumn (stripEnds M.X N.X) (stripEnds M.X N.X) T.figure)) ∧
        IsIntervalValue Z Xd f r (e i) ψ ψ' (fillingVector Z.map Z.unit W)) :
    IsCorrelator Z Xd
      (∑ i, TensorCat.ribbonScalarDim k θ (U i) • ∑ α, G i (b i α) (b' i α)) := by
  choose T hT hval W hw hfig hv using hW
  have hPd : ∀ i, P i = discPairing k θ M N (e i) := fun i => (hP i).eq_discPairing hθ hd hZ
  have hsum := sum_smul_vector_handles_eq_edge Z hθ hd hA hμΔ U bar e inferInstance huniq M N P
    (fun i ψ ψ' => by rw [hPd i]; exact FrobeniusNetwork.discComposite_eq (e i) ψ ψ')
    n (fun i => b i) b' hb hΦ hR₁ hR₂
    (T := fun i α => T i (b i α) (b' i α)) (fun i α => hT i _ _) hT₀ (fun i α => hval i _ _) hval₀
    (W := fun i α => W i (b i α) (b' i α)) (fun i α => ⟨hw i _ _, hfig i _ _⟩) ⟨hW₀.1, hfig₀⟩
  refine ⟨W₀, hW₀, hsum.symm.trans ?_⟩
  simp only [(hG _ _ _ _).2 (hv _ _ _)]

end DefectTQFT.FRS

end

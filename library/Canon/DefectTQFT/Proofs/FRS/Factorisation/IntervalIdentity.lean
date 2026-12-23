/-
The identity between the glued fillings of a cut along an interval and the filling of the sheet.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.SpaceColumn
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Identity
import Canon.Lemmas.TensorCat.Premodular

/-!
# The interval identity for fillings

If fillings on connecting manifolds of one double agree outside one embedded column and show
there drawings with the values of the handles with dual bases of boundary fields, respectively of
the edge between the two lines, then the sum of the vectors of the handles, weighted with the
dimensions, is the vector of the edge.

## Main results

* `DefectTQFT.FRS.sum_smul_vector_handles_eq_edge`: the identity.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj RibbonGraphB DGGPR DGGPR.Spanning BordismB
open DefectTQFT.RT Set
open DefectTQFT.FrobeniusNetwork (coaction pairing discComposite)
open scoped Manifold ContDiff

noncomputable section

universe w v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A]

/-- **The interval identity for fillings.** -/
theorem sum_smul_vector_handles_eq_edge (Z : RTTheory k θ d) (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ)
    (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    {I : Type} [Fintype I] (U : I → C) (bar : I → I) (e : ∀ i, U i ≅ ((U (bar i))ᘁ : C))
    (hU : ∀ i, Simple (U i)) (huniq : ∀ S : C, Simple S → ∃! i, Nonempty (S ≅ U i))
    (M N : Mod C A)
    (P : ∀ i, boundaryFields k M N (U i) →ₗ[k] boundaryFields k N M (U (bar i)) →ₗ[k] k)
    (hP : ∀ i ψ ψ', discComposite k θ M.X N.X (U i) (U (bar i)) ψ.1 ψ'.1 =
      P i ψ ψ' • (e i).hom)
    (n : I → ℕ) (b : ∀ i, Fin (n i) → boundaryFields k M N (U i))
    (b' : ∀ i, Module.Basis (Fin (n i)) k (boundaryFields k N M (U (bar i))))
    (hb : ∀ i a a', P i (b i a) (b' i a') = (Pi.single a 1 : _ → k) a')
    {X : WorldSheet k A} {D : Double X} {Φ : ℝ × ℝ × ℝ → X.carrier × ℝ} {U₀ : Set (ℝ × ℝ × ℝ)}
    (hΦ : IsSpaceMap D Φ U₀)
    {R : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → X.carrier × ℝ) × Arrow C)}
    (hR₁ : ∀ z ∈ R.1, z.1 ∉ Φ '' columnSlab) (hR₂ : ∀ w ∈ R.2, ∀ q, w.1 q ∉ Φ '' column)
    {T : ∀ i, Fin (n i) → Diagram (stripEnds M.X N.X) (stripEnds M.X N.X)}
    {T₀ : Diagram (stripEnds M.X N.X) (stripEnds M.X N.X)}
    (hT : ∀ i a c, ∀ q ∈ unitSquare, ((T i a).plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((T i a).plaque c) q (0, 1) = (0, 0, s))
    (hT₀ : ∀ c, ∀ q ∈ unitSquare, (T₀.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (T₀.plaque c) q (0, 1) = (0, 0, s))
    (hval : ∀ i a, (T i a).presentedVal hθ.1.2 (isCentred_stripEnds M.X N.X)
        (isCentred_stripEnds M.X N.X) =
      (handleDrawing (b' i a).1 ((TensorCat.ribbonScalarDim k θ (U i))⁻¹ • (e i).inv)
        (b i a).1).presentedVal hθ.1.2 (isCentred_stripEnds M.X N.X)
          (isCentred_stripEnds M.X N.X))
    (hval₀ : T₀.presentedVal hθ.1.2 (isCentred_stripEnds M.X N.X) (isCentred_stripEnds M.X N.X) =
      (edgeDrawing (coaction A M.X) (coaction A N.X) (pairing A)).presentedVal hθ.1.2
        (isCentred_stripEnds M.X N.X) (isCentred_stripEnds M.X N.X))
    {W : ∀ i, Fin (n i) → DecoratedCobordism DecoratedSurface.empty D.surface}
    {W₀ : DecoratedCobordism DecoratedSurface.empty D.surface}
    (hW : ∀ i a, (W i a).weight = 0 ∧ ∃ j, D.IsConnectingManifold (W i a).toBordismB j ∧
      readFigure j (W i a).graph.figure = R ⊔ Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
        (drawingColumn (stripEnds M.X N.X) (stripEnds M.X N.X) (T i a).figure))
    (hW₀ : W₀.weight = 0 ∧ ∃ j, D.IsConnectingManifold W₀.toBordismB j ∧
      readFigure j W₀.graph.figure = R ⊔ Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
        (drawingColumn (stripEnds M.X N.X) (stripEnds M.X N.X) T₀.figure)) :
    ∑ i, TensorCat.ribbonScalarDim k θ (U i) • ∑ a, fillingVector Z.map Z.unit (W i a) =
      fillingVector Z.map Z.unit W₀ := by
  classical
  have := hθ.1.1
  have hc : ∀ i, TensorCat.ribbonScalarDim k θ (U i) ≠ 0 := fun i => by
    have := hU i
    exact TensorCat.ribbonScalarDim_ne_zero k θ (U i)
  have hsum := sum_presentedVal_handleDrawing (k := k) hθ.1.2 hA hμΔ U bar e hU huniq
    (fun i => TensorCat.ribbonScalarDim k θ (U i)) hc M N P hP n b b' hb
  choose hw j hj hfig using hW
  obtain ⟨hw₀, j₀, hj₀, hfig₀⟩ := hW₀
  have h := sum_smul_fillingVector_eq_zero_of_spaceMap Z hθ hd hΦ (isCentred_stripEnds M.X N.X)
    (isCentred_stripEnds M.X N.X)
    (F := fun o : Option (Σ i, Fin (n i)) => o.elim T₀ fun x => T x.1 x.2)
    (fun o => o.rec hT₀ fun x => hT x.1 x.2)
    (fun o => o.elim (-1) fun x => TensorCat.ribbonScalarDim k θ (U x.1))
    (by
      rw [Fintype.sum_option, Fintype.sum_sigma]
      simp only [Finset.smul_sum] at hsum
      simp only [Option.elim_none, Option.elim_some, neg_smul, one_smul, hval, hval₀, hsum,
        neg_add_cancel])
    hR₁ hR₂ (M := fun o => o.elim W₀ fun x => W x.1 x.2)
    (fun o => o.rec hw₀ fun x => hw x.1 x.2)
    (j := fun o => o.rec j₀ fun x => j x.1 x.2)
    (fun o => o.rec hj₀ fun x => hj x.1 x.2) (fun o => o.rec hfig₀ fun x => hfig x.1 x.2)
  rw [Fintype.sum_option, Fintype.sum_sigma] at h
  simp only [Option.elim_none, Option.elim_some, neg_smul, one_smul] at h
  simp only [Finset.smul_sum]
  exact (eq_neg_of_add_eq_zero_right h).trans (neg_neg _)

end DefectTQFT.FRS

end

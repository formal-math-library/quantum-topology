/-
The Reshetikhin–Turaev theory of a modular category exists.
-/
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.DefectTQFT.Proofs.RT.Functor.Extension
import Canon.DefectTQFT.Proofs.RT.Functor.Filling
import Canon.DefectTQFT.Proofs.RT.Functor.Forget
import Canon.DefectTQFT.Proofs.RT.Functor.Rank
import Canon.DefectTQFT.Proofs.RT.Surgery.ClosedValue
import Canon.DefectTQFT.RT.Theory
import Canon.DGGPR.Proofs.AdmissibleTQFT
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.CutRelationOfModels
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfCut
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumCut
import Canon.DGGPR.Proofs.ClosedInvariant.TradeLaw
import Canon.DGGPR.Proofs.Local.Substitution
import Canon.DGGPR.Proofs.Spanning.Compression.Compress
import Canon.DGGPR.Proofs.Spanning.FingerSpanning
import Canon.DGGPR.Proofs.Spanning.Neck.Main
import Canon.Lyubashenko.Proofs.Bichrome.Generator

/-!
# Existence of the Reshetikhin–Turaev theory

The universal construction on the graph invariant of closed cobordisms is a symmetric monoidal
functor with finite-dimensional spaces.  On admissible cobordisms it is the construction for a
finite ribbon category, in which every object is projective; a small loop coloured by the unit
changes no value and makes every cobordism admissible.

## Main results

* `DefectTQFT.RT.exists_isGraphTQFT_rank`: the theory as data, with the bound on dimensions
  by spanning fillings.
* `DefectTQFT.RT.exists_isGraphTQFT`: the theory as data.
* `DefectTQFT.RT.exists_rtTheory`: the bundled theory, with finite-dimensional spaces.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DGGPR.Spanning DGGPR.Universal
open scoped Manifold ContDiff

noncomputable section

universe v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- An extension of the renormalised invariant exists, and every surface has finitely many
fillings that span beside every surface for it. -/
private theorem exists_spanning (d : SurgeryData k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) :
    ∃ (Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      (DecoratedSurface.empty : DecoratedSurface C) → k)
      (hZ : IsInvariantExtension θ d.hF d.Λ d.t D (TensorCat.gaussSum k θ (-1)) Z),
      ∀ S : Cob (cobordismLaws C), ∃ (n : ℕ) (g : Fin n → (𝟙_ (Cob (cobordismLaws C)) ⟶ S)),
        SpansBeside (value hZ.congr) g := by
  obtain ⟨F, i, hF, w, m, ε, θF, Λ, t, hC, h1, hθ, hu, -, hw, hnd, hm, hε, hθF, hΛ, hΛi, hdp,
    hdm, hd, hd0, ht, -, hN, -⟩ := d
  dsimp only
  have hne : TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1) ≠ 0 := by rw [hd]; exact hd0
  have hD' : D ^ 2 = TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1) := hD.trans hd.symm
  have hδ : D / TensorCat.gaussSum k θ (-1) ≠ 0 := div_ne_zero
    (fun h => hne (by rw [← hD', h, zero_pow two_ne_zero])) (right_ne_zero_of_mul hne)
  obtain ⟨Z, hcongr, -, hmul, hclosed, hparts⟩ :=
    ClosedInvariant.exists_closedInvariant (θ := θ) (hF := hF) (Λ := Λ) (t := t) (D := D) hδ
      (fun N _ _ _ _ _ _ o T hT => ((Lyubashenko.renormalized_invariant_proved hC h1 hθ hu).2 hF hm
        hε hθF hΛ hΛi hdp hdm hne hD' ht T hT).1)
      fun N _ _ _ _ _ _ o T hT => ((Lyubashenko.renormalized_invariant_proved hC h1 hθ hu).2 hF hm
        hε hθF hΛ hΛi hdp hdm hne hD' ht T hT).2
  have hZ : IsInvariantExtension θ hF Λ t D (TensorCat.gaussSum k θ (-1)) Z :=
    ⟨hcongr, hmul, hclosed, hparts⟩
  refine ⟨Z, hZ, fun S => hZ.exists_spansBeside_unit (fun S => ?_) (fun S hS hb => ?_)
    (fun S hS hb hne' => ?_) S⟩
  · exact hZ.exists_finger hC (hZ.eq_of_eval_eq hC h1 hθ hu hm hε hΛi ht) S
  · obtain ⟨G, -, -, hepi, -⟩ := Lyubashenko.Bichrome.exists_generator hC hF
    exact hZ.exists_compress G (fun p hp => hZ.exists_trade_law hC h1 hθ hu hm hε hθF hΛ hΛi hdp
      hdm hne hD' ht hepi p hp) S hS hb
  · refine hZ.neck_of_cutRelation hC h1 hu ht (normalised_ne_zero hu hne hN)
      (fun row h hrow n x y hxy => ?_) S hS hb hne'
    exact SphereSum.isCutRelation_of_models hZ.congr hZ.mul
      (fun X X' hX hX' hwt hXc M N _ _ f hf g hg TX T φ₁ φ₂ e hTX hT hcut =>
        SphereSum.eq_sum_of_selfFigureCuts hC h1 hθ hu hF hw hnd hm hε hθF hΛ hΛi hdp hdm hne hD'
          ht hN hZ row h hrow x y hxy X X' hX hX' hwt hXc M N f hf g hg TX T φ₁ φ₂ e hTX hT hcut)
      (fun X X' hX hX' hXc ι e φ φ' hcut hι hcomp =>
        SphereSum.eq_sum_of_separatingCuts hC h1 hθ hu hF hm hε hθF hΛ hΛi hdp hdm hne hD' ht hN
          hZ row h hrow x y hxy X X' hX hX' hXc ι e φ φ' hcut hι hcomp)

/-- **The theory exists, bounded by spanning fillings**: for an extension of the renormalised
invariant, the dimension of the space of a surface is at most the number of fillings that span
beside every surface for it. -/
theorem exists_isGraphTQFT_rank (hθ : TensorCat.IsModular k θ) (d : SurgeryData k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) :
    ∃ (Z₀ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        (DecoratedSurface.empty : DecoratedSurface C) → k)
      (hZ₀ : IsInvariantExtension θ d.hF d.Λ d.t D (TensorCat.gaussSum k θ (-1)) Z₀)
      (obj : DecoratedSurface C → ModuleCat.{v} k)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty),
      ReshetikhinTuraev.IsGraphTQFT k θ D obj map μ u ∧ (∀ S, Module.Finite k (obj S)) ∧
      ∀ (S : DecoratedSurface C) (n : ℕ) (g : Fin n → (𝟙_ (Cob (cobordismLaws C)) ⟶ ⟨S⟩)),
        SpansBeside (value hZ₀.congr) g → Module.finrank k (obj S) ≤ n := by
  obtain ⟨Z, hcongr, hmul, hone, hconn, hagree, hsub⟩ := exists_closedValue hθ hD
  obtain ⟨Z₀, hZ₀, hspans⟩ := exists_spanning d hD
  have hvalue : value (L := cobordismLaws C) hZ₀.congr =
      value (L := cobordismLaws C) fun X X' _ _ h => hcongr X X' h := funext fun f => by
    induction f using Quotient.inductionOn with | _ M => ?_
    exact (hagree d Z₀ hZ₀ M.1 M.2).symm
  obtain ⟨objF, mapF, μF, uF, hF, hU, hvalF⟩ := exists_isAdmissibleTQFT (cobordismLaws C)
    (fun M N X _ _ h => hmul M N X h) (fun I _ h => hone I h) (fun X X' _ _ h => hcongr X X' h)
    (hvalue ▸ hspans)
  obtain ⟨obj, mapA, μ, u, hA, hfin, hspan, hsep, hval⟩ :=
    exists_moduleCat_of_fgModuleCat hF hU hvalF
  obtain ⟨map, hfun, huniv, hvalue', -⟩ := exists_isGraphFunctor_of_admissible hA hspan hsep
    (fun {X X'} h => LocallyEquivalent.value_eq (θ := θ) (Z := Z) hcongr (fun E V hE hV => by
      have h0 := hsub V E ![1, -1] hV (by simp [hE])
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h0
      exact h0) h) hval
    (fun M => exists_isAdmissible_locallyEquivalent d.hθ (d.projective _) M)
  refine ⟨Z₀, hZ₀, obj, map, μ, u,
    SkeinStructure.IsGraphTQFT.intro_weightless hfun
      (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings huniv)
      (fun _ => SkeinStructure.GraphBasis.IsUniversalConstruction.separates huniv) (fun X hX => ?_),
    hfin, fun S n g hg => ?_⟩
  · obtain ⟨T, hT, hex, hz⟩ := hconn X hX
    exact ⟨T, hT, hex, fun z h => by rw [hvalue' X, hz z h]⟩
  · refine finrank_le_of_spansBeside hA hspan hsep (fun X X' _ _ h => hcongr X X' h)
      (fun f f' => ?_) hval (hvalue ▸ hg)
    induction f using Quotient.inductionOn with | _ M => ?_
    induction f' using Quotient.inductionOn with | _ N => ?_
    exact hmul _ _ _ (Cob.isGluing_glue M N)

/-- **The Reshetikhin–Turaev theory exists**, with finite-dimensional spaces. -/
theorem exists_isGraphTQFT (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) :
    ∃ (obj : DecoratedSurface C → ModuleCat.{v} k)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty),
      ReshetikhinTuraev.IsGraphTQFT k θ D obj map μ u ∧ ∀ S, Module.Finite k (obj S) := by
  obtain ⟨d⟩ := nonempty_surgeryData (k := k) hθ
  obtain ⟨-, -, obj, map, μ, u, h, hfin, -⟩ := exists_isGraphTQFT_rank hθ d hD
  exact ⟨obj, map, μ, u, h, hfin⟩

/-- **The bundled Reshetikhin–Turaev theory exists**, and its spaces are finite-dimensional. -/
theorem exists_rtTheory (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) :
    ∃ Z : RTTheory k θ D, ∀ S, Module.Finite k (Z.obj S) := by
  obtain ⟨obj, map, μ, u, h, hfin⟩ := exists_isGraphTQFT hθ hD
  exact ⟨⟨obj, map, μ, u, h⟩, hfin⟩

end DefectTQFT.RT

end

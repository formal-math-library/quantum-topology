/-
The two-handle formula for gl₂ over the colimit of the cables.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Existence
import Canon.Lasagna.SphereProduct.Proofs.CapCup.KhRTwo
import Canon.Lasagna.SphereProduct.Proofs.ColimitRelators
import Canon.Lasagna.SphereProduct.Proofs.LikePair.LikeBound
import Canon.Lasagna.SphereProduct.Proofs.TwoHandle

/-!
# The two-handle formula over the colimit of the cables

Every permutation of the parallels of a cable acts by exactly one map, as the exchanges satisfy the
Coxeter relations, and so does the birth of a pair of parallels.  The colimit under these maps is
the cabled homology, which makes up the skein lasagna module of the 2-handlebody.

## Main results

* `StatementNotions.existsUnique_isPairInsertion`: the map of a dotted annulus.
* `Lasagna.skeinModule_classPiece_cabledKhovanov_proved`
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology

noncomputable section

namespace StatementNotions

open Lasagna

attribute [local instance] optionOrder

/-- **The birth of a pair of parallels acts by exactly one map**: `gl₂` homology has one dot, and
all annuli born along a component act alike. -/
theorem existsUnique_isPairInsertion {k : Type} [Field k] [CharZero k]
    (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}) {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (c : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    ∃! φ : ∀ d : ℤ × ℤ, K.1.space (cable T c) d →ₗ[k]
        K.1.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) (d + (0, 2)),
      IsPairInsertion K T i φ := by
  have hK := GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2
  refine existsUnique_of_exists_of_unique ?_ fun φ ψ ⟨E, x, hx, hE⟩ ⟨F, y, hy, hF⟩ => ?_
  · obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T c i
    obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo hK
    exact (IsPairInsertion.exists_inTheory ⟨hx, hE⟩).imp fun _ h => h.1
  · obtain rfl := Theory.isDot_unique hK.hasUnlinkValues hx.1 hy.1
    have key : K.1.dotMap E x = K.1.dotMap F x :=
      (K.1.dotMap_eq_strandDot_comp_bareMap hx.2 (by simp) x).trans
        (K.1.dotMap_eq_strandDot_comp_bareMap hy.2 (by simp) x).symm
    refine funext fun d => LinearMap.ext fun v => DirectSum.of_injective (β := fun p =>
      K.1.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) p) _
        ((hE d v).symm.trans (Eq.trans ?_ (hF d v)))
    have h := LinearMap.congr_fun key (DirectSum.of (fun q => K.1.space (cable T c) q) d v)
    rwa [Theory.dotMap_of, Theory.dotMap_of] at h

/-- **Every permutation of the parallels acts by exactly one map**, as the exchanges satisfy the
Coxeter relations. -/
theorem existsUnique_isStrandPermutation {k : Type} [Field k] [CharZero k]
    (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}) {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    {c : (Fin m → ℕ) × (Fin m → ℕ)} (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) :
    ∃! f, IsStrandPermutation K T σ f := by
  have hK := GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo hK
  exact (hK.exchangeRelations hx (fun S => hK.hasLikeBound S.toSphere) T).existsUnique_inTheory
    (hK.factorsThroughSymmetricGroups T) (exists_capCupDiagram T) σ

end StatementNotions

namespace Lasagna

/-- **The two-handle formula for `gl₂`.**

Route: the source cites Manolescu and Neithalath's Theorem 1.1, which is
`StatementNotions.exists_classPiece_equiv_cabledHomology` for the cabled homology in which braids
permute the parallels and the undotted annuli are killed.  That the latter may be left out, their
Proposition 3.8, is part of `StatementNotions.exists_cabledColimit_equiv`: the colimit of the cables
is this homology.  Grigsby, Licata and Wehrli's theorem that braids act through permutations is
`Lasagna.Theory.IsKhRTwo.factorsThroughSymmetricGroups`; permutations of parallels and births of
pairs act by exactly one map (`StatementNotions.existsUnique_isStrandPermutation`,
`StatementNotions.existsUnique_isPairInsertion`).  The functorial `gl₂` homology of links in the
sphere, which Morrison, Walker and Wedrich construct, is
`KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra`; it is `KhR₂` by
`Lasagna.GlTwo.isKhRTwo_of_isFoamKhRAlgebra`. -/
theorem skeinModule_classPiece_cabledKhovanov_proved (k : Type) [Field k] [CharZero k] :
    (∃ A : Theory.{0} k 2, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}) {n : ℕ}
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Knot.Tube L),
      (∀ (c : (Fin n → ℕ) × (Fin n → ℕ)) (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))),
        ∃! f : ∀ d : ℤ × ℤ, Module.End k (K.1.space (cable T c) d),
          StatementNotions.IsStrandPermutation K T σ f) ∧
      (∀ (c : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n),
        ∃! φ : ∀ d : ℤ × ℤ, K.1.space (cable T c) d →ₗ[k]
            K.1.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) (d + (0, 2)),
          StatementNotions.IsPairInsertion K T i φ) ∧
      (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
        (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
        (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
        (η : Fin n → ℂ × ℂ → W), IsHandleMaps o T g η) ∧
      ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
        [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W)
        (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W),
        IsHandleMaps o T g η →
        ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin n → ℤ),
          IsHandleCoordinates o g η T κ ∧
          ∀ α : Fin n → ℤ,
            ∃ e : StatementNotions.CabledColimit K T α ≃ₗ[k]
                SkeinModule.classPiece o K.1 (κ.symm α),
              (∀ p : ℤ × ℤ,
                (StatementNotions.CabledColimit.gradedPiece K T α p).map
                    ((SkeinModule.classPiece o K.1 (κ.symm α)).subtype.comp e.toLinearMap) =
                  SkeinModule.classPiece o K.1 (κ.symm α) ⊓
                    SkeinModule.gradedPiece K.1 o (OrientedFramedLink.empty (𝓡∂ 4) W) p) ∧
              ∀ (c : (Fin n → ℕ) × (Fin n → ℕ)) (hc : ∀ i, (c.1 i : ℤ) - c.2 i = α i) (d : ℤ × ℤ)
                (v : K.1.space (cable T c) d)
                (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T c)),
                IsCoreFilling g η T F →
                  (e (StatementNotions.CabledColimit.mk c hc d v) : SkeinModule K.1 o _) =
                    SkeinModule.mk ⟨1, fun _ => cable T c, F, fun _ => d, fun _ => v⟩ := by
  refine ⟨KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra le_rfl, fun K n L T => ?_⟩
  have hK := GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2
  obtain ⟨hW, h⟩ := (StatementNotions.exists_classPiece_equiv_cabledHomology k).2 K.1 hK L T
  refine ⟨fun c σ => StatementNotions.existsUnique_isStrandPermutation K T σ,
    StatementNotions.existsUnique_isPairInsertion K T, hW, ?_⟩
  intro W _ _ _ _ o g η hη
  obtain ⟨-, κ, hκ, h⟩ := h W o g η hη
  refine ⟨κ, hκ, fun α => ?_⟩
  obtain ⟨e, he, hc⟩ := h α
  obtain ⟨i, him, hip⟩ := StatementNotions.exists_cabledColimit_equiv K hK T α
  refine ⟨i.trans e, fun p => ?_, fun c hc' d v F hF => ?_⟩
  · rw [← he, ← hip, ← Submodule.map_comp]
    rfl
  · rw [LinearEquiv.trans_apply, him]
    exact hc c hc' d v F hF

end Lasagna

end

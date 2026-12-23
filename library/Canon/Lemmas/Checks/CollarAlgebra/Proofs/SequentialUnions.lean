/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.Exhaustion
import Canon.Lemmas.Checks.CollarAlgebra.Proofs.Cocones
import Canon.Lemmas.FurtherNotions.GluedExcision.LittleIntervals

/-!
# Continuity of functors on manifolds, read from increasing sequences of open sets

Two sequences of objects over a `B`-manifold that consist of embeddings with the same images are
equivalent, and so are their cones. So a functor is continuous when for every increasing sequence of
open sets that cover a manifold the inclusions exhibit its value on the manifold as the colimit of
its values on the open sets.

## Main results

* `BManifold.areNaturallyEquivalent_cocone_of_isByEmbeddings`
* `BManifold.isContinuous_iff_exists`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set Checks.CollarAlgebra

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {T : Type 1} [Category.{1} T] {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌}
  [IsManifoldProperty P]

/-- **Diagrams over a manifold by embeddings with the same images have equivalent cones.** -/
theorem areNaturallyEquivalent_cocone_of_isByEmbeddings
    [Quasicategory (underlying (mfldTensor.proj B P) : SSet.{1})]
    {d d' : nerve T ⟶ altSliceOver (SSet.yonedaEquiv.symm M)}
    (hd : IsByEmbeddings B ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
      (underlying (mfldTensor.proj B P)).ι))
    (hd' : IsByEmbeddings B ((d' ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
      (underlying (mfldTensor.proj B P)).ι))
    (h : ∀ t : T, overRange M (d.app _ (nerveEquiv.symm t)) =
      overRange M (d'.app _ (nerveEquiv.symm t))) :
    AreNaturallyEquivalent ((d ▷ Δ[1]) ≫ altSliceOver.cocone M)
      ((d' ▷ Δ[1]) ≫ altSliceOver.cocone M) := by
  obtain ⟨W, hW, hcone⟩ := exists_models_of_isByEmbeddings d hd
  obtain ⟨W', hW', hcone'⟩ := exists_models_of_isByEmbeddings d' hd'
  have hle (t : T) : W.obj t ≤ W'.obj t := fun x hx => (hW' t x).1 (h t ▸ (hW t x).2 hx)
  have hle' (t : T) : W'.obj t ≤ W.obj t := fun x hx => (hW t x).1 ((h t).symm ▸ (hW' t x).2 hx)
  let Q := SSet.coneChainSquare W W' (fun t => Model.le_self (W.obj t))
    (fun t => Model.le_self (W'.obj t)) hle le_rfl
  have hM (d : nerve T ⟶ altSliceOver (SSet.yonedaEquiv.symm M)) :
      ι₁ ≫ (d ▷ Δ[1]) ≫ altSliceOver.cocone M = SSet.const M := by
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, SSet.comp_const]
  have h₀ : ι₀ ≫ Q ≫ Model.chainsMap (memberObj M) =
      ((d ▷ Δ[1]) ≫ altSliceOver.cocone M) ≫ underlyingMember B P := by
    rw [← Category.assoc ι₀, ι₀_coneChainSquare, Category.assoc, hcone]
  have h₁ : ι₁ ≫ Q ≫ Model.chainsMap (memberObj M) =
      ((d' ▷ Δ[1]) ≫ altSliceOver.cocone M) ≫ underlyingMember B P := by
    rw [← Category.assoc ι₁, ι₁_coneChainSquare, Category.assoc, hcone']
  have h₂ : ι₁ ▷ Δ[1] ≫ Q ≫ Model.chainsMap (memberObj M) =
      SSet.const ((underlyingMember B P).app _ M) := by
    have e : (ι₁ : nerve T ⟶ _) ≫ ι₁ ▷ Δ[1] ≫ Q ≫ Model.chainsMap (memberObj M) =
        SSet.const ((underlyingMember B P).app _ M) := by
      rw [ι₁_comp_assoc, h₁, ← Category.assoc, hM d', SSet.const_comp]
    rw [← Category.assoc (ι₁ ▷ Δ[1]), ι₁_whiskerRight_coneChainSquare, SSet.const_comp] at e ⊢
    rw [SSet.comp_const] at e
    exact (SSet.comp_const (fst _ _) _).symm.trans ((congrArg (fst _ Δ[1] ≫ ·) e).trans
      (SSet.comp_const _ _))
  obtain ⟨S, hS, hS₀, hS₁, -⟩ := exists_cone_homotopy ((Export.isRightFibration_iff_o _).2
    (underlyingMember_isRightFibration B P)) _ h₀ h₁ (hM d) (hM d') h₂
  exact ⟨S, hS₀, hS₁, isInvertibleTransformation_of_rightFibration (g := 𝟙 _) (k := Q)
    (underlyingMember_isRightFibration B P)
    (hS.trans (by rw [id_whiskerRight, Category.id_comp]))
    (isInvertibleEdge_coneChainSquare W W' _ _ _ hle')⟩

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q] {F : mfldTensor B P ⟶ V}

/-- **A functor is continuous exactly when its value on a manifold is the colimit of its values on
every increasing sequence of open sets that cover it**: the open sets are manifolds with the
restricted structures, related by their inclusions. -/
theorem isContinuous_iff_exists (hF : F ≫ q = mfldTensor.proj B P) :
    IsContinuous B q F ↔ ∀ (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)
      (U : ℕ → Set (memberSpace M).space.carrier), (∀ j, IsOpen (U j)) → Monotone U →
      ⋃ j, U j = Set.univ →
      ∃ (d : nerve (ULift.{1} ℕ) ⟶ altSliceOver (SSet.yonedaEquiv.symm M))
        (h : nerve (ULift.{1} ℕ) ⊗ Δ[1] ⟶ (underlying q : SSet.{1}))
        (x : (underlying q : SSet.{1}) _⦋0⦌),
        (∀ k, overRange M (d.app _ (nerveEquiv.symm (ULift.up k))) =
          Sigma.mk (onlyMember M) '' U k) ∧
        IsByEmbeddings B ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
          (underlying (mfldTensor.proj B P)).ι) ∧
        h ≫ (underlying q).ι = (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
          (underlying (mfldTensor.proj B P)).ι ≫ F ∧
        x.1 = F.app _ M.1 ∧ IsColimitCocone h x := by
  refine ⟨fun h M U hU hm hc => ?_, fun H M d' hm hc hd' => ?_⟩
  · obtain ⟨d, hd, he⟩ := exists_exhaustionDiagram M U hU hm
    obtain ⟨k, x, hk⟩ := h M d (fun i j hij => by simpa only [hd] using Set.image_mono (hm hij)) (by
      simp only [hd, ← Set.image_iUnion, hc]
      exact Set.eq_univ_of_forall fun p => by
        obtain ⟨y, rfl⟩ := exists_eq_point M p
        exact ⟨y, trivial, rfl⟩) he
    exact ⟨d, k, x, hd, he, hk⟩
  · have : InnerFibration (mfldTensor.proj B P) := innerFibration_mfldTensor_proj B P
    have : Quasicategory (underlying (mfldTensor.proj B P) : SSet.{1}) := quasicategory_fibre _ _
    have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q _
    obtain ⟨W, hW, -⟩ := exists_models_of_isByEmbeddings d' hd'
    let U (k : ℕ) : Set (memberSpace M).space.carrier := {x | x ∈ (W.obj (ULift.up k)).image}
    have hU (k : ℕ) : overRange M (d'.app _ (nerveEquiv.symm (ULift.up k))) =
        Sigma.mk (onlyMember M) '' U k := by
      ext p
      obtain ⟨x, rfl⟩ := exists_eq_point M p
      refine (hW (ULift.up k) x).trans ⟨fun h => ⟨x, h, rfl⟩, ?_⟩
      rintro ⟨y, hy, hyx⟩
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hyx).2
      exact hy
    obtain ⟨d, k, x, hd, he, hk, hx, hcol⟩ := H M U (fun j => (W.obj (ULift.up j)).image.isOpen)
      (fun i j hij y hy => by
        have h := hm hij
        simp only [hU] at h
        obtain ⟨z, hz, hzy⟩ := h ⟨y, hy, rfl⟩
        obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hzy).2
        exact hz) (by
        simp only [hU, ← Set.image_iUnion] at hc
        exact Set.eq_univ_of_forall fun y => by
          obtain ⟨z, hz, hzy⟩ := hc.symm ▸ Set.mem_univ (⟨onlyMember M, y⟩ : Points M)
          obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hzy).2
          exact hz)
    let G := underlyingMap F hF
    have hG (d : nerve (ULift.{1} ℕ) ⟶ altSliceOver (SSet.yonedaEquiv.symm M)) :
        (((d ▷ Δ[1]) ≫ altSliceOver.cocone M) ≫ G) ≫ (underlying q).ι = (d ▷ Δ[1]) ≫
          altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫ F := by
      simp only [G, Category.assoc, underlyingMap_ι]
    obtain rfl : k = ((d ▷ Δ[1]) ≫ altSliceOver.cocone M) ≫ G :=
      (cancel_mono (underlying q).ι).1 (hk.trans (hG d).symm)
    obtain rfl : x = G.app _ M := Subtype.ext hx
    have e : AreNaturallyEquivalent (((d' ▷ Δ[1]) ≫ altSliceOver.cocone M) ≫ G)
        (((d ▷ Δ[1]) ≫ altSliceOver.cocone M) ≫ G) :=
      areNaturallyEquivalent_comp_trans (areNaturallyEquivalent_cocone_of_isByEmbeddings hd' he
        fun t => (hU t.down).trans (hd t.down).symm) (𝟙 _) G (areNaturallyEquivalent_refl _)
    have hK (x : (underlying q : SSet.{1}) _⦋0⦌) : IsColimitCocone
        (SSet.const x : nerve (ULift.{1} ℕ) ⊗ Δ[1] ⟶ (underlying q : SSet.{1})) x :=
      have h : SSet.IsContractible (nerve (ULift.{1} ℕ)) :=
        isContractible_nerve_of_isCofiltered.{1, 0} (I := ULift.{1} ℕ)
      FurtherNotions.GluedExcision.isColimitCocone_const_of_isContractible h
        (nerveEquiv.symm (ULift.up 0 : ULift.{1} ℕ)) x
    have hx' : ι₁ ≫ ((d' ▷ Δ[1]) ≫ altSliceOver.cocone M) ≫ G = SSet.const (G.app _ M) := by
      rw [Category.assoc, ι₁_comp_assoc, reassoc_of% (altSliceOver.ι₁_cocone M), SSet.const_comp,
        SSet.comp_const]
    exact ⟨_, G.app _ M, hG d', rfl,
      FurtherNotions.GluedExcision.isColimitCocone_of_areNaturallyEquivalent hK hx' hcol e⟩

end BManifold

/-
Lemmas only: the gradings of a diagram of a knot with its basepoints exchanged.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.ReferenceShift
import Canon.Lemmas.Grid.TileSurface.TildeTop
import Canon.Lemmas.FurtherNotions.KnotFloer.NonVanishing
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.HatAtBasepoints

/-!
# The gradings of the exchanged diagram

A graded part of a diagram of a knot, with a Maslov grading `M` and an Alexander grading `A`, gives
one of the exchanged diagram with the gradings `M - 2 A` and `-A`.  For the conjugate path the
homology of the latter is that of the disks of the diagram that avoid the second basepoint.

## Main definition

* `ComparisonTheorems.HatHomology.exchangedPart`: the part of the exchanged diagram.

## Main results

* `ComparisonTheorems.HatHomology.nonempty_supportedHomology_equiv_exchanged`: the homology.

This file contains lemmas and one auxiliary definition.
-/

open scoped Manifold ContDiff
open Set Finsupp HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis FurtherNotions.LinkKnotFloer
open FurtherNotions.KnotFloer (mem_offCurves_of_isKnotDiagram)
open FarFloer.Signs (toBasedDiagram)

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}
  {K : Knot.Link (𝓡 3) Y 1}
  (hK : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
    (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
    (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)
  (hd : 0 < D.genus + 1 - 1) (N : GradedPart (toBasedDiagram (AnalyticBridge.pointed D hd)) {z})

/-- A graded part of a diagram of a knot as one of the exchanged diagram. -/
def exchangedPart : GradedPart (toBasedDiagram (exchanged hK hd)) {toConj D.Surface D.basepoint} where
  gens := {x | (conjugateGenerator D).symm x ∈ N.gens}
  maslov x := N.maslov ((conjugateGenerator D).symm x) -
    2 * N.alexander ((conjugateGenerator D).symm x)
  alexander x := -N.alexander ((conjugateGenerator D).symm x)
  mem_of_class {x y} ψ hx := by
    have H := isConjugateCurves_conjugateDiagram D
    obtain ⟨x, rfl⟩ := (conjugateGenerator D).surjective x
    obtain ⟨y, rfl⟩ := (conjugateGenerator D).surjective y
    obtain ⟨φ, rfl⟩ := (H.classEquiv x.1 y.1).surjective ψ
    change (conjugateGenerator D).symm (conjugateGenerator D x) ∈ N.gens at hx
    change (conjugateGenerator D).symm (conjugateGenerator D y) ∈ N.gens
    rw [Equiv.symm_apply_apply] at hx ⊢
    exact N.mem_of_class φ hx
  sub_eq {x y ψ μ f} hx hμ hf := by
    have H := isConjugateCurves_conjugateDiagram D
    obtain ⟨x, rfl⟩ := (conjugateGenerator D).surjective x
    obtain ⟨y, rfl⟩ := (conjugateGenerator D).surjective y
    obtain ⟨φ, rfl⟩ := (H.classEquiv x.1 y.1).surjective ψ
    change (conjugateGenerator D).symm (conjugateGenerator D x) ∈ N.gens at hx
    rw [Equiv.symm_apply_apply] at hx
    have hw := DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
      (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => D.basepoint) (fun _ => rfl) 0
    have hw' : toConj D.Surface D.basepoint ∈ offCurves (range ∘ (exchanged hK hd).lower)
        (range ∘ (exchanged hK hd).upper) := fun h => h.elim
      (fun h => let ⟨j, s, hs⟩ := mem_iUnion.1 h
        (hw j).2 ⟨s, (toConj D.Surface).injective hs⟩)
      fun h => let ⟨j, s, hs⟩ := mem_iUnion.1 h
        (hw j).1 ⟨s, (toConj D.Surface).injective hs⟩
    have hμ' := (hasClassMaslovIndex_classEquiv_iff H φ μ).1 hμ
    have hn := (hasClassMultiplicity_classEquiv_iff H z φ _).1
      ((hf _ ((exchanged hK hd).w_notMem (0 : Fin 1)) _).2 rfl)
    have hm := (hasClassMultiplicity_classEquiv_iff H D.basepoint φ _).1 ((hf _ hw' _).2 rfl)
    obtain ⟨g, hg⟩ := exists_isDomain φ
    obtain ⟨h₁, h₂⟩ := N.sub_eq hx hμ' hg
    have hgw := (hg _ ((AnalyticBridge.pointed D hd).w_notMem (0 : Fin 1)) _).1 hm
    have hgz := (hg _ (mem_offCurves_of_isKnotDiagram hK) _).1 hn
    have hsum : ∑ i, f ((exchanged hK hd).w i) = f (toConj D.Surface z) :=
      Fin.sum_univ_one fun _ => f (toConj D.Surface z)
    have hsum' : ∑ i, g ((AnalyticBridge.pointed D hd).w i) = g D.basepoint :=
      Fin.sum_univ_one fun _ => g D.basepoint
    rw [hsum', Finset.sum_singleton] at h₂
    rw [hsum'] at h₁
    rw [hsum, Finset.sum_singleton, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change _ = g D.basepoint at hgw
    constructor <;> linarith

/-- Two endomorphisms with the same entries have the same homology. -/
theorem nonempty_supportedHomology_equiv_of_entries {G G' k : Type*} [CommRing k] (e : G ≃ G')
    {δ : (G →₀ k) →ₗ[k] (G →₀ k)} {δ' : (G' →₀ k) →ₗ[k] (G' →₀ k)}
    (h : ∀ x y, δ' (single (e x) 1) (e y) = δ (single x 1) y) (s t : Set G') :
    Nonempty (supportedHomology δ' s t ≃ₗ[k] supportedHomology δ (e ⁻¹' s) (e ⁻¹' t)) := by
  have hcomm : δ' ∘ₗ lmapDomain k k e = lmapDomain k k e ∘ₗ δ := by
    refine lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    obtain ⟨y, rfl⟩ := e.surjective y
    change δ' (mapDomain e (single x 1)) (e y) = mapDomain e (δ (single x 1)) (e y)
    rw [mapDomain_single, mapDomain_apply e.injective, h]
  have key := Grid.nonempty_cyclesModBoundaries_map_equiv δ δ' (lmapDomain k k e)
    (mapDomain_injective e.injective) (LinearMap.congr_fun hcomm) (supported k k (e ⁻¹' s))
    (supported k k (e ⁻¹' t))
  rw [lmapDomain_supported, lmapDomain_supported, image_preimage_eq _ e.surjective,
    image_preimage_eq _ e.surjective] at key
  exact ⟨key.some.symm⟩

/-- So have their parts that keep the levels. -/
theorem levelPart_single_apply_of_equiv {G G' k : Type*} [CommRing k] (e : G ≃ G')
    {δ : (G →₀ k) →ₗ[k] (G →₀ k)} {δ' : (G' →₀ k) →ₗ[k] (G' →₀ k)}
    (h : ∀ x y, δ' (single (e x) 1) (e y) = δ (single x 1) y) {A : G → ℤ} {A' : G' → ℤ}
    (hA : ∀ x, A' (e x) = A x) (x y : G) :
    levelPart A' A' δ' (single (e x) 1) (e y) = levelPart A A δ (single x 1) y := by
  by_cases hl : A y = A x
  · rw [levelPart_single_apply_of_eq ((hA y).trans (hl.trans (hA x).symm)),
      levelPart_single_apply_of_eq hl, h]
  · rw [levelPart_single_apply_of_ne fun h => hl ((hA y).symm.trans (h.trans (hA x))),
      levelPart_single_apply_of_ne hl]

/-- The homology depends only on the endomorphism on the basis vectors of the two sets. -/
theorem nonempty_supportedHomology_equiv_of_forall_eq {G k : Type*} [CommRing k]
    {δ δ' : (G →₀ k) →ₗ[k] (G →₀ k)} {s t : Set G}
    (h : ∀ x ∈ s ∪ t, δ (single x 1) = δ' (single x 1)) :
    Nonempty (supportedHomology δ s t ≃ₗ[k] supportedHomology δ' s t) := by
  have h : EqOn δ δ' (supported k k (s ∪ t)) := by
    rw [supported_eq_span_single]
    exact LinearMap.eqOn_span (forall_mem_image.2 h)
  have hs : LinearMap.ker δ ⊓ supported k k s = LinearMap.ker δ' ⊓ supported k k s :=
    Submodule.ext fun v => and_congr_left fun hv => by
      change δ v = 0 ↔ δ' v = 0
      rw [h (supported_mono subset_union_left hv)]
  have ht : (supported k k t).map δ = (supported k k t).map δ' :=
    Submodule.ext fun v => exists_congr fun w => and_congr_right fun hw => by
      rw [h (supported_mono subset_union_right hw)]
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hs) (Submodule.ext fun v => ?_)⟩
  rw [Submodule.mem_map_equiv, Submodule.mem_comap, ht]
  rfl

include hK in
/-- On a graded part the disks that keep the Alexander grading are the same for both basepoints. -/
theorem GradedPart.levelPart_hatAt_single {J : D.StructurePath} {x : D.Generator}
    (hx : x ∈ N.gens) : levelPart (fun x => -N.alexander x) (fun x => -N.alexander x) (hatAt D J z)
      (single x 1) = levelPart N.alexander N.alexander (hatAt D J D.basepoint) (single x 1) := by
  ext y
  let A : D.Generator → ℤ := fun x => -N.alexander x
  by_cases h : N.alexander y = N.alexander x
  · rw [levelPart_single_apply_of_eq (show A y = A x from congrArg Neg.neg h),
      levelPart_single_apply_of_eq h]
    refine hatAt_single_apply_eq hK fun φ m n hm hn => ?_
    obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex (D := AnalyticBridge.pointed D hd) φ
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have h₁ := (N.sub_eq hx hμ hf).2
    have hw := (hf _ ((AnalyticBridge.pointed D hd).w_notMem (0 : Fin 1)) _).1 hm
    have hz := (hf _ (mem_offCurves_of_isKnotDiagram hK) _).1 hn
    have hsum : ∑ i, f ((AnalyticBridge.pointed D hd).w i) = f D.basepoint :=
      Fin.sum_univ_one fun _ => f D.basepoint
    change m = f D.basepoint at hw
    rw [hsum, Finset.sum_singleton, h, sub_self, ← hz, ← hw] at h₁
    exact sub_eq_zero.1 h₁.symm
  · rw [levelPart_single_apply_of_ne fun h' : A y = A x => h (neg_injective h'),
      levelPart_single_apply_of_ne h]

/-- **The homology of the exchanged diagram** for the conjugate path is that of the disks of the
diagram that avoid the second basepoint, and the associated graded complexes are the same. -/
theorem nonempty_supportedHomology_equiv_exchanged {J : D.StructurePath}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) :
    (∀ m : ℤ, Nonempty (supportedHomology ((exchanged hK hd).hatDifferential
          (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J))
        ((exchangedPart hK hd N).gens ∩ {x | (exchangedPart hK hd N).maslov x = m})
        ((exchangedPart hK hd N).gens ∩ {x | (exchangedPart hK hd N).maslov x = m + 1})
        ≃ₗ[ZMod 2] supportedHomology (hatAt D J z)
          (N.gens ∩ {x | N.maslov x - 2 * N.alexander x = m})
          (N.gens ∩ {x | N.maslov x - 2 * N.alexander x = m + 1}))) ∧
      ∀ b : ℤ × ℤ, (exchangedPart hK hd N).rank
          (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) b =
        N.rank J (b.1 - 2 * b.2, -b.2) := by
  let e := conjugateGenerator D
  have hg : ∀ x, e x ∈ (exchangedPart hK hd N).gens ↔ x ∈ N.gens := fun x => by
    change e.symm (e x) ∈ N.gens ↔ _
    rw [Equiv.symm_apply_apply]
  have hM : ∀ x, (exchangedPart hK hd N).maslov (e x) = N.maslov x - 2 * N.alexander x :=
    fun x => by
      change N.maslov (e.symm (e x)) - 2 * N.alexander (e.symm (e x)) = _
      rw [Equiv.symm_apply_apply]
  have hA : ∀ x, (exchangedPart hK hd N).alexander (e x) = -N.alexander x := fun x => by
    change -N.alexander (e.symm (e x)) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨fun m => ?_, fun b => ?_⟩
  · have key := nonempty_supportedHomology_equiv_of_entries e (hatDifferential_exchanged hK hd hJ)
      ((exchangedPart hK hd N).gens ∩ {x | (exchangedPart hK hd N).maslov x = m})
      ((exchangedPart hK hd N).gens ∩ {x | (exchangedPart hK hd N).maslov x = m + 1})
    have hs : ∀ k, e ⁻¹' ((exchangedPart hK hd N).gens ∩ {x | (exchangedPart hK hd N).maslov x = k})
        = N.gens ∩ {x | N.maslov x - 2 * N.alexander x = k} := fun k => Set.ext fun x =>
      and_congr (hg x) (by rw [mem_ofPred_eq, mem_ofPred_eq, hM])
    rwa [hs, hs] at key
  · have key := nonempty_supportedHomology_equiv_of_entries e
      (δ := levelPart (fun x => -N.alexander x) (fun x => -N.alexander x) (hatAt D J z))
      (δ' := levelPart (exchangedPart hK hd N).alexander (exchangedPart hK hd N).alexander
        ((exchanged hK hd).hatDifferential
          (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J)))
      (levelPart_single_apply_of_equiv e (hatDifferential_exchanged hK hd hJ) hA)
      ((exchangedPart hK hd N).gens ∩
        {x | ((exchangedPart hK hd N).maslov x, (exchangedPart hK hd N).alexander x) = b})
      ((exchangedPart hK hd N).gens ∩ {x |
        ((exchangedPart hK hd N).maslov x, (exchangedPart hK hd N).alexander x) = b + (1, 0)})
    have hs : ∀ k k' : ℤ × ℤ, k.1 - 2 * k.2 = k'.1 → -k.2 = k'.2 → e ⁻¹'
        ((exchangedPart hK hd N).gens ∩
          {x | ((exchangedPart hK hd N).maslov x, (exchangedPart hK hd N).alexander x) = k}) =
        N.gens ∩ {x | (N.maslov x, N.alexander x) = k'} := fun k k' h₁ h₂ => Set.ext fun x =>
      and_congr (hg x) (by
        rw [mem_ofPred_eq, mem_ofPred_eq, hM, hA, Prod.ext_iff, Prod.ext_iff]
        simp only
        omega)
    rw [hs b (b.1 - 2 * b.2, -b.2) rfl rfl, hs (b + (1, 0)) ((b.1 - 2 * b.2, -b.2) + (1, 0))
      (by simp; ring) (by simp)] at key
    have h := (nonempty_supportedHomology_equiv_of_forall_eq
      (s := N.gens ∩ {x | (N.maslov x, N.alexander x) = (b.1 - 2 * b.2, -b.2)})
      (t := N.gens ∩ {x | (N.maslov x, N.alexander x) = (b.1 - 2 * b.2, -b.2) + (1, 0)})
      fun x hx => N.levelPart_hatAt_single hK hd (J := J)
        (hx.elim And.left And.left)).some.finrank_eq
    rw [← hatDifferential_pointed hd] at h
    exact key.some.finrank_eq.trans h

end ComparisonTheorems.HatHomology

end

/-
The weights of the composites of two fillings that differ by surgery.
-/
import Canon.Bridge.Proofs.BHMV.Maslov
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.DGGPR.CobordismOperations
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.LinkingRelation
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.SurgeryWeight

/-!
# The shift of weights under surgery in a filling

When a filling is surgery along tubes on another one, the weights of their composites with a
common cobordism differ by an amount free of that cobordism plus a difference of signatures, that
of any symmetric matrix allowing the values on the tubes in the composite less that of its block
of the presenting link.

## Main results

* `Canon.WeightedBordism.exists_weight_comp_shift`: in the other part of the library, with arbitrary target.
* `DGGPR.Spanning.exists_weight_gluing_shift`: for gluings of decorated cobordisms.
-/

noncomputable section

open Set Function Topology LinearMap
open scoped Manifold ContDiff

namespace Canon.WeightedBordism

/-- Surgery along tubes in a filling shifts the weights of composites by an integer free of the
other factor plus the difference of signatures of a matrix allowing the values on the tubes in a
part of the composite that holds them. -/
theorem exists_weight_comp_shift {S₀ S : ExtendedSurface} [IsEmpty S₀.surface.carrier]
    (x x' : WeightedBordism S₀ S) {n : ℕ} {τ : Fin n → Circle × ℂ → x.bordism.carrier}
    {σ : Fin n → Circle × ℂ → x'.bordism.carrier} {ψ : x.bordism.carrier → x'.bordism.carrier}
    (h : x.bordism.IsSurgeryAlong x'.bordism τ σ ψ) :
    ∃ s : ℤ, ∀ {U : ExtendedSurface} (y : WeightedBordism S U) {Z : Type} [TopologicalSpace Z]
      (f : Z → (x.bordism.comp y.bordism).carrier) (_ : Continuous f) (_ : Injective f)
      (θ : Fin n → Circle × ℂ → Z) (hθ : IsEmbeddedTubeFamily θ)
      (_ : ∀ i p, f (θ i p) = x.bordism.compTubes y.bordism τ i p) {k : ℕ}
      (A : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℤ) (_ : A.IsSymm)
      (_ : ∀ u, hθ.values u ∈ linkingRelation A),
      (x'.comp y).weight = (x.comp y).weight + s +
        (IntegralForm.signature A - IntegralForm.signature A.toBlocks₁₁) := by
  refine ⟨x'.weight - x.weight - maslovIndex (tubesForm (Fin n)) (ker (fst ℝ _ _))
    (ker (snd ℝ _ _)) (relationPreimage (x.bordism.exteriorRelation
      h.gluing.link.isEmbeddedTubeFamily h.range_subset) S.lagrangian),
    fun {U} y Z _ f hf hfi θ hθ hfθ k A hA hval => ?_⟩
  have hlink := Bordism.isFramedLinkTubes_compTubes y.bordism h.gluing.link h.range_subset
  have hint := x.bordism.range_compTubes_subset h.range_subset y.bordism
  have hlag : IsLagrangian (tubesForm (Fin n)) (relationPreimage
      ((x.bordism.comp y.bordism).exteriorRelation hlink.isEmbeddedTubeFamily hint)
        U.lagrangian) :=
    IsLagrangian.relationPreimage tubesForm_isAlt U.surface.cupForm_isAlt
      tubesForm_nondegenerate U.surface.cupForm_nondegenerate
      ((x.bordism.comp y.bordism).isLagrangian_exteriorRelation hlink hint) U.isLagrangian
  let g : C(coresExterior θ, coresExterior (x.bordism.compTubes y.bordism τ)) :=
    ⟨fun z => ⟨f z, fun hm => z.2 (by
      obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨i, c, hfi ((hfθ i (c, 0)).trans hc)⟩)⟩,
      (hf.comp continuous_subtype_val).subtype_mk _⟩
  have hle : relationPreimage
      ((x.bordism.comp y.bordism).exteriorRelation hlink.isEmbeddedTubeFamily hint)
        U.lagrangian ≤ linkingRelation A := by
    intro v hv
    obtain ⟨w, -, hmem⟩ := mem_relationPreimage.1 hv
    obtain ⟨u, rfl, -⟩ := (Bordism.mem_exteriorRelation _ _ _).1 hmem
    rw [← hθ.values_map hlink.isEmbeddedTubeFamily g fun i p => Subtype.ext (hfθ i _)]
    exact hval _
  rw [x.weight_comp_of_isSurgeryAlong x' h y, eq_linkingRelation_of_le hA hlag hle,
    maslovIndex_linkingRelation hA]

end Canon.WeightedBordism

namespace DGGPR.Spanning

open CategoryTheory BordismB

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} [IsEmpty S.surface.carrier] (V W : DecoratedCobordism S T) {n : ℕ}
  {τ : Fin n → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin n → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier}

/-- **The shift of weights.**  If the manifold of the filling `W` is surgery on that of `V`, the
weights of their gluings with any cobordism differ by an integer free of it plus the difference of
signatures of every symmetric matrix allowing the values on the tubes in a part of the gluing that
holds them. -/
theorem exists_weight_gluing_shift
    (h : V.toBordismB.toOther.IsSurgeryAlong W.toBordismB.toOther
      (fun i p => V.toBordismB.toOtherPoint (τ i p))
      (fun i p => W.toBordismB.toOtherPoint (σ i p))
      (fun x => W.toBordismB.toOtherPoint (ψ (V.toBordismB.toOtherPoint.symm x)))) :
    ∃ s : ℤ, ∀ {T' : DecoratedSurface C} {N : DecoratedCobordism T T'}
      {V' W' : DecoratedCobordism S T'} (_ : V.IsGluing N V') (_ : W.IsGluing N W')
      {j₁ : V.toBordismB.carrier → V'.toBordismB.carrier}
      {j₂ : N.toBordismB.carrier → V'.toBordismB.carrier}
      (_ : BordismB.IsGluing V.toBordismB N.toBordismB V'.toBordismB j₁ j₂)
      {Z : Type} [TopologicalSpace Z] (e : Z → V'.toBordismB.carrier) (_ : Continuous e)
      (_ : Injective e) (θ : Fin n → Circle × ℂ → Z) (hθ : Canon.IsEmbeddedTubeFamily θ)
      (_ : ∀ i p, e (θ i p) = j₁ (τ i p)) {k : ℕ}
      (A : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℤ) (_ : A.IsSymm)
      (_ : ∀ u, hθ.values u ∈ Canon.linkingRelation A),
      W'.weight = V'.weight + s +
        (Canon.IntegralForm.signature A - Canon.IntegralForm.signature A.toBlocks₁₁) := by
  let x : ExtendedBordismB S.toExtendedSurface T.toExtendedSurface := ⟨V.toBordismB, V.weight⟩
  let x' : ExtendedBordismB S.toExtendedSurface T.toExtendedSurface := ⟨W.toBordismB, W.weight⟩
  have : IsEmpty S.toExtendedSurface.toOther.surface.carrier := ‹IsEmpty S.surface.carrier›
  obtain ⟨s, hs⟩ := Canon.WeightedBordism.exists_weight_comp_shift x.toOtherWeighted
    x'.toOtherWeighted h
  refine ⟨s, fun {T' N V' W'} hV hW {j₁ j₂} hg {Z} _ e hec hei θ hθ heθ {k} A hA hval => ?_⟩
  obtain ⟨i₁, i₂, hi, -, -, -, β, hβ, hwV⟩ := hV
  obtain ⟨k₁, k₂, hk, -, -, -, β', hβ', hwW⟩ := hW
  let y : ExtendedBordismB T.toExtendedSurface T'.toExtendedSurface := ⟨N.toBordismB, N.weight⟩
  have eV : V'.weight = (x.toOtherWeighted.comp y.toOtherWeighted).weight :=
    ExtendedBordismB.IsGluing.weight_eq_other (X := ⟨V'.toBordismB, V'.weight⟩) (W₁ := x)
      (W₂ := y) (j₁ := j₁) (j₂ := j₂) ⟨hg, β, hβ, hwV⟩
  have eW : W'.weight = (x'.toOtherWeighted.comp y.toOtherWeighted).weight :=
    ExtendedBordismB.IsGluing.weight_eq_other (X := ⟨W'.toBordismB, W'.weight⟩) (W₁ := x')
      (W₂ := y) (j₁ := k₁) (j₂ := k₂) ⟨hk, β', hβ', hwW⟩
  obtain ⟨φ, -, -, -, hl, -⟩ := hg.exists_toOtherDiffeomorph
  rw [eV, eW]
  refine hs y.toOtherWeighted (fun z => φ.symm (V'.toBordismB.toOtherPoint (e z))) ?_ ?_ θ hθ
    (fun i p => ?_) A hA hval
  · exact φ.symm.continuous.comp (V'.toBordismB.toOtherDiffeomorph.continuous.comp hec)
  · exact φ.symm.injective.comp (V'.toBordismB.toOtherPoint.injective.comp hei)
  · refine φ.injective ((φ.apply_symm_apply _).trans ?_)
    rw [heθ, ← hl]
    rfl

end DGGPR.Spanning

end

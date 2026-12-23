/-
Composition of decorated cobordisms with decorated cobordisms without points on the right.
-/
import Canon.CGP.ZInvariant
import Canon.Lemmas.CGP.EmptyGluing
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Gluing with a cobordism without points on the right

For a decorated surface `S` without points, a decorated cobordism `M` to `S` can be followed by
the decorated cobordism without points of weight `n` from `S` to `S`.  The result is `M` with
the weight `M.weight + n`, and every such gluing is diffeomorphic to it.  The same holds for a
gluing with any decorated cobordism without points from `S` to `S`.

## Main results

* `CGP.DecoratedCobordism.isGluing_ofIsEmpty_right`: the model of the gluing.
* `CGP.DecoratedCobordism.IsGluing.isDiffeomorphic_of_isEmpty_right`: every gluing is
  diffeomorphic to the model.
* `CGP.DecoratedCobordism.IsDiffeomorphic.reweight`: diffeomorphism of decorated cobordisms
  stays when the weights are shifted by the same integer.
* `CGP.DecoratedCobordism.isGluing_reweight_left_iff`,
  `CGP.DecoratedCobordism.isGluing_reweight_iff`: a shift of the weight moves between the factors
  and the result of a gluing.
* `CGP.DecoratedCobordism.IsValue.reweight`: a shift of the weight multiplies `Z` by a power
  of `δ`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

namespace DecoratedCobordism

variable {E S : DecoratedSurface r}

/-- Diffeomorphic decorated cobordisms stay diffeomorphic when their weights are shifted by the
same integer. -/
theorem IsDiffeomorphic.reweight {S' : DecoratedSurface r} {M M' : DecoratedCobordism S S'}
    (h : M.IsDiffeomorphic M') (n : ℤ) :
    DecoratedCobordism.IsDiffeomorphic { M with weight := M.weight + n }
      { M' with weight := M'.weight + n } := by
  obtain ⟨ψ, hψ, hfig, hc, hw⟩ := h
  exact ⟨ψ, hψ, hfig, hc, by simp [hw]⟩

/-- A shift of the weight of the first factor of a gluing may be put on the second. -/
theorem isGluing_reweight_left_iff {S' S'' : DecoratedSurface r} (M : DecoratedCobordism S S')
    (N : DecoratedCobordism S' S'') (X : DecoratedCobordism S S'') (n : ℤ) :
    DecoratedCobordism.IsGluing { M with weight := M.weight + n } N X ↔
      M.IsGluing { N with weight := N.weight + n } X := by
  constructor <;> rintro ⟨j₁, j₂, h, hs, hf, hf', hc, β, hβ, hw⟩ <;>
    refine ⟨j₁, j₂, h, hs, hf, hf', hc, β, hβ, hw.trans ?_⟩ <;>
    simp only <;> ring

/-- A shift of the weight of the first factor of a gluing is a shift of the weight of the
result. -/
theorem isGluing_reweight_iff {S' S'' : DecoratedSurface r} (M : DecoratedCobordism S S')
    (N : DecoratedCobordism S' S'') (X : DecoratedCobordism S S'') (n : ℤ) :
    DecoratedCobordism.IsGluing { M with weight := M.weight + n } N X ↔
      M.IsGluing N { X with weight := X.weight + -n } := by
  constructor <;> rintro ⟨j₁, j₂, h, hs, hf, hf', hc, β, hβ, hw⟩ <;>
    refine ⟨j₁, j₂, h, hs, hf, hf', hc, β, hβ, ?_⟩ <;>
    simp only at hw ⊢ <;> linarith

/-- A shift of the weight by `n` multiplies a value of `Z` by `δ ^ n`, `δ = λ Δ₊`. -/
theorem IsValue.reweight {E' : DecoratedSurface r} {X : DecoratedCobordism S E'} {z : ℂ}
    (h : X.IsValue z) (n : ℤ) (hδ : lambda r * deltaPlus r ≠ 0) :
    DecoratedCobordism.IsValue { X with weight := X.weight + n }
      ((lambda r * deltaPlus r) ^ n * z) := by
  obtain ⟨hr, h4, m, U, v, hc, hd, hU, hv, rfl⟩ := h
  refine ⟨hr, h4, m, U, v, hc, hd, hU, hv, ?_⟩
  show _ = (lambda r * deltaPlus r) ^ (X.weight + n) * _
  rw [zpow_add₀ hδ]
  ring

variable [IsEmpty S.surface.carrier]

/-- For a decorated surface `S` without points, the decorated cobordism `M` with the weight
`M.weight + n` is a gluing of `M` and the decorated cobordism without points of weight `n` from
`S` to `S`. -/
theorem isGluing_ofIsEmpty_right (M : DecoratedCobordism E S) (n : ℤ) :
    M.IsGluing (ofIsEmpty S S n) { M with weight := M.weight + n } := by
  refine ⟨id, fun x => isEmptyElim x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact BordismB.IsGluing.mk continuous_id continuous_of_discreteTopology
      Function.injective_id (fun x => isEmptyElim x) (by simp)
      (fun _ w => isEmptyElim w)
      (fun w _ => (Diffeomorph.refl (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞).isLocalDiffeomorph w)
      (fun w _ => Manifold.Orientation.preservesAt_id _ w)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun p => isEmptyElim p.2⟩
  · show M.graph.support = _
    rw [image_id]
    have h0 : (ofIsEmpty S S n).graph.support = ∅ :=
      eq_empty_of_forall_notMem fun x _ => isEmptyElim x
    rw [h0, image_empty, union_empty]
  · show {z ∈ M.graph.figure.1 | z.1 ∉ range _} = _
    rw [ManifoldFigure.map_id]
    ext z
    constructor
    · rintro ⟨hz, -⟩
      exact Or.inl hz
    · rintro (hz | ⟨w, -, -⟩)
      · exact ⟨hz, fun ⟨b, _⟩ => isEmptyElim b⟩
      · exact isEmptyElim w.1
  · show M.graph.figure.2 = _
    rw [ManifoldFigure.map_id]
    ext z
    constructor
    · exact Or.inl
    · rintro (hz | ⟨w, -, -⟩)
      · exact hz
      · exact isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
  · set B := M.graph.basePoints ∪ Subtype.val ⁻¹'
      ((id ∘ M.toBordismB.outEnd) '' range S.base) with hB
    have hι : MapsTo (ContinuousMap.id ↥(M.graph.support)ᶜ) B M.graph.basePoints := by
      rintro x (hx | ⟨b, -, -⟩)
      · exact hx
      · exact isEmptyElim b
    have hκ : MapsTo (ContinuousMap.id ↥(M.graph.support)ᶜ) M.graph.basePoints B :=
      fun x hx => Or.inl hx
    have key : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        (ContinuousMap.id _) hκ
        (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (ContinuousMap.id _) hι
          M.cohomologyClass) = M.cohomologyClass := by
      rw [relativeCohomology.map_map ℤ _ 1 (ContinuousMap.id _) (ContinuousMap.id _) hι hκ _
        (fun _ h => h)]
      exact LinearMap.congr_fun (relativeCohomology.map_id (R := ℤ)
        (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (S := M.graph.basePoints) (n := 1)
        (h := fun _ h => h)) _
    exact ⟨relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (ContinuousMap.id _)
        hι M.cohomologyClass,
      ⟨ContinuousMap.id _, hκ, fun _ => rfl, key⟩,
      ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
        fun x => isEmptyElim x.1, fun x => isEmptyElim x.1,
        (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩,
      ⟨ContinuousMap.id _, hκ, fun _ => rfl, key⟩⟩
  · obtain ⟨β, hβ, -⟩ := S.surface.exists_isIntersectionForm_isLagrangian_of_isEmpty ⊥
    have hsub := subsingleton_singularCohomology_surface S
    refine ⟨β, hβ, ?_⟩
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
    rfl

/-- For a decorated surface `S` without points, a gluing `X` of a decorated cobordism `M` with a
decorated cobordism `N` without points from `S` to `S` is diffeomorphic to `M` with the weight
`M.weight + N.weight`. -/
theorem IsGluing.isDiffeomorphic_of_isEmpty_right {M X : DecoratedCobordism E S}
    {N : DecoratedCobordism S S} (h : M.IsGluing N X) [IsEmpty N.toBordismB.carrier] :
    DecoratedCobordism.IsDiffeomorphic { M with weight := M.weight + N.weight } X := by
  have hw := h.weight_eq_add
  obtain ⟨j₁, j₂, ⟨⟨hc₁, -⟩, ⟨hinj, -⟩, ⟨hcov, -⟩, hloc, -, -, hin, -⟩, hsupp, hfig₁, hfig₂,
    ⟨c, hc, -, hX⟩, -⟩ := h
  have hseam : ∀ w, w ∉ M.toBordismB.outCollar '' {p | p.1.1 0 = 0} := by
    rintro w ⟨p, -, -⟩
    exact isEmptyElim p.2
  have hsurj : Function.Surjective j₁ := by
    intro x
    have hx : x ∈ range j₁ ∪ range j₂ := by rw [hcov]; exact mem_univ x
    rcases hx with hx | ⟨w, -⟩
    · exact hx
    · exact isEmptyElim w
  have hldiff : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ :=
    fun w => (hloc w (hseam w)).1
  let ψ := hldiff.diffeomorphOfBijective ⟨hinj, hsurj⟩
  have hψj : (ψ : M.toBordismB.carrier → X.toBordismB.carrier) = j₁ := rfl
  obtain ⟨ι, hι, hιψ, hιc⟩ := hc
  obtain ⟨κ, hκ, hκψ, hκc⟩ := hX
  have hι' : MapsTo ι M.graph.basePoints X.graph.basePoints := fun x hx => by
    rcases hι hx with hx' | ⟨b, -, -⟩
    · exact hx'
    · exact isEmptyElim b
  refine ⟨ψ, ⟨fun w => (hloc w (hseam w)).2, hin, ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩,
    ManifoldFigure.IsSame.of_eq (Prod.ext ?_ ?_), ⟨ι, hι', fun x => hιψ x, ?_⟩, hw.symm⟩
  · rw [hψj]
    have h2 : (N.graph.figure.map j₂).1 = ∅ :=
      eq_empty_of_forall_notMem fun z ⟨w, _, _⟩ => isEmptyElim w.1
    rw [h2, union_empty] at hfig₁
    rw [← hfig₁]
    refine sep_eq_self_iff_mem_true.2 fun z _ => ?_
    rintro ⟨b, -⟩
    exact isEmptyElim b
  · rw [hψj, hfig₂]
    have h2 : (N.graph.figure.map j₂).2 = ∅ :=
      eq_empty_of_forall_notMem fun z ⟨w, _, _⟩ =>
        isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
    rw [h2, union_empty]
  · have hcomp : MapsTo (κ.comp ι) M.graph.basePoints
        (X.graph.basePoints ∪ Subtype.val ⁻¹' ((j₁ ∘ M.toBordismB.outEnd) '' range S.base)) :=
      fun x hx => hκ (hι' hx)
    have hid : κ.comp ι = ι := ContinuousMap.ext fun x => Subtype.ext (hκψ (ι x))
    show relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι' X.cohomologyClass = M.cohomologyClass
    rw [← hκc, relativeCohomology.map_map ℤ _ 1 κ ι hκ hι' _ hcomp,
      relativeCohomology.map_congr ℤ _ 1 hcomp hι hid, hιc]

end DecoratedCobordism

end CGP

/-
A Spin^c structure of a cylinder restricts to the same class on its two ends.
-/
import Canon.Bordism.Ends
import Canon.HeegaardFloer.TorsionStructure
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.FloerAnalysis.SpinCFour.OutwardNormal
import Canon.Lemmas.FloerAnalysis.SpinCFour.RestrictionUnique
import Canon.Lemmas.FloerAnalysis.SpinCFour.SliceField
import Canon.Lemmas.HeegaardFloer.Reversal.Restriction
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Manifold.SurgeryTrace.Link

/-!
# The ends of a cylinder

The trace of the surgery along no sphere is a cylinder.  Its ends are diffeomorphic, and the
diffeomorphism carries the restriction of a `Spin^c` structure to the bottom to that to the top.

## Main results

* `FloerAnalysis.exists_diffeomorph_isCarriedBy`.
-/

open scoped Manifold ContDiff
open Module Set Manifold SmoothEulerStructure

noncomputable section

namespace FloerAnalysis

section Sum

variable {X Y Y' : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'} {j : Y → X} {j' : Y' → X}
  {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
  {v : ∀ p : Y ⊕ Y', TangentSpace (𝓡 3) p}

/-- A positive normal along a disjoint union is one along each of the two pieces. -/
theorem IsPositiveNormal.of_sum (h : IsPositiveNormal (o.sum o') (Sum.elim j j') J v) :
    IsPositiveNormal o j J (fun y => v (Sum.inl y)) ∧
      IsPositiveNormal o' j' J (fun y => v (Sum.inr y)) := by
  have e : ∀ y : Y, mfderiv (𝓡 3) (𝓡∂ 4) (Sum.elim j j') (Sum.inl y) =
      mfderiv (𝓡 3) (𝓡∂ 4) j y := fun y => by
    rw [← mfderiv_comp_inl, Sum.elim_comp_inl]
  have e' : ∀ y : Y', mfderiv (𝓡 3) (𝓡∂ 4) (Sum.elim j j') (Sum.inr y) =
      mfderiv (𝓡 3) (𝓡∂ 4) j' y := fun y => by
    rw [← mfderiv_comp_inr, Sum.elim_comp_inr]
  let P : ∀ x : X, EuclideanSpace ℝ (Fin 3) →
      _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)) → Prop := fun x u o D =>
    (∀ w, (J x : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (D u) ≠ D w) ∧
      ∀ b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), b 0 = u →
        (J x : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (D (b 1)) = D (b 2) →
          (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o
  exact ⟨fun y => (congrArg (P (j y) (v (Sum.inl y)) (o.toFun y)) (e y)).mp (h (Sum.inl y)),
    fun y => (congrArg (P (j' y) (v (Sum.inr y)) (o'.toFun y)) (e' y)).mp (h (Sum.inr y))⟩

end Sum

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}

/-- The outgoing end of the trace of the surgery along no sphere is diffeomorphic to the incoming
end. -/
theorem exists_diffeomorph_of_isLinkTraceWith {k m : ℕ}
    {T : Fin 0 → FramedSphere.Embedding M.orientation k m}
    {c : M.carrier × unitInterval → W.carrier}
    {h : Fin 0 → EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W.carrier}
    (hW : FramedSphere.IsLinkTraceWith T N.orientation W.orientation (Sum.elim W.inEnd W.outEnd)
      c h) :
    ∃ Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation Φ ∧
      ∀ x, W.outEnd (Φ x) = c (x, 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, i, B, -, hi, hinj, ho, him, hout, -⟩ := hW
  rw [iUnion_of_empty, compl_empty] at hi hinj ho him hout
  rw [iUnion_of_empty, compl_empty, image_univ, range_eq_univ] at him
  have hb : ∀ y, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) i y) := fun y => by
    obtain ⟨A, hA, -⟩ := ho y (mem_univ y)
    rw [← show ⇑A = mfderiv (𝓡 3) (𝓡 3) i y from funext hA]
    exact A.bijective
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i := fun y =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun z => contMDiffOn_univ.1 hi z) (hb y)
  let Ψ := hl.diffeomorphOfBijective ⟨injOn_univ.1 hinj, him⟩
  refine ⟨Ψ.symm, Orientation.Preserves.diffeomorph_symm (f := Ψ) fun y => ho y (mem_univ y),
    fun x => ?_⟩
  rw [show W.outEnd (Ψ.symm x) = c (i (Ψ.symm x), 1) from hout _ (mem_univ _) fun a => a.elim0]
  exact congrArg (fun x => c (x, 1)) (Ψ.apply_symm_apply x)

/-- **A `Spin^c` structure of a cylinder restricts to the same class on its two ends.** -/
theorem exists_diffeomorph_isCarriedBy {k m : ℕ}
    {T : Fin 0 → FramedSphere.Embedding M.orientation k m}
    {c : M.carrier × unitInterval → W.carrier}
    {h : Fin 0 → EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W.carrier}
    (hW : FramedSphere.IsLinkTraceWith T N.orientation W.orientation (Sum.elim W.inEnd W.outEnd)
      c h)
    {s : SpinCStructure W.orientation} {t : VectorFieldClass (𝓡 3) M.carrier}
    {t' : VectorFieldClass (𝓡 3) N.carrier} (hs : RestrictsTo M.orientation W.inEnd s t)
    (hs' : RestrictsTo N.orientation W.outEnd s t') :
    ∃ Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation Φ ∧
      (∀ x, W.outEnd (Φ x) = c (x, 1)) ∧ IsCarriedBy Φ t t' := by
  obtain ⟨Φ, hΦ, hout⟩ := exists_diffeomorph_of_isLinkTraceWith hW
  obtain ⟨he, -, -, -, -, -, -, hsm, -, hin, -, hbd, -⟩ := hW
  have hsm' := fun z => hsm z fun hz => hz.2.elim fun a _ => a.elim0
  have hc : ContMDiff ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ c := fun z => (hsm' z).1
  have hd : ∀ z, Function.Bijective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c z) := fun z => by
    let D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c z).toLinearMap
    exact ⟨(hsm' z).2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D)
      (by simp)).1 (hsm' z).2⟩
  obtain ⟨S, rfl⟩ := Quot.exists_rep s
  have e0 : (W.inEnd : M.carrier → W.carrier) = fun x => c (x, 0) := funext hin
  have hb0 : ∀ x, (𝓡∂ 4).IsBoundaryPoint (c (x, 0)) := fun x => hin x ▸ hs.1.2.2.2 x
  have hb1 : ∀ x, (𝓡∂ 4).IsBoundaryPoint (c (x, 1)) := fun x => hout x ▸ hs'.1.2.2.2 (Φ x)
  have hP : ∀ {x}, (𝓡∂ 4).IsBoundaryPoint x → x ∉ S.punctures := fun hb hx =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (S.isInterior _ hx) hb
  have hw0 := isRelativeVectorField_sliceField hc hd S fun x => hP (hb0 x)
  have hw1 := isRelativeVectorField_sliceField hc hd S fun x => hP (hb1 x)
  let v : ∀ p : M.carrier ⊕ N.carrier, TangentSpace (𝓡 3) p := Sum.rec
    (fun x => sliceField c S.J (x, 0))
    (fun y => -pushField (𝓡 3) (𝓡 3) Φ (fun x => sliceField c S.J (x, 1)) y)
  have hpos := isPositiveNormal_of_isOutwardPointing hbd S (v := v) ?_
  · rw [Orientation.neg_sum, Orientation.neg_neg] at hpos
    obtain ⟨h0, h1⟩ := hpos.of_sum
    have h1' := h1.neg
    rw [Orientation.neg_neg] at h1'
    refine ⟨Φ, hΦ, hout, _, hw1, _, isRelativeVectorField_pushField Φ hw1, ?_, ?_,
      pushField_diffeomorph_apply Φ _⟩
    · exact (Quotient.sound (homologous_sliceField hc hd he.injective S (fun x => hP (hb0 x))
        fun x => hP (hb1 x))).symm.trans
          (RestrictsTo.eq_of_restrictsTo ⟨hs.1, S, rfl, _, hw0, h0, rfl⟩ hs)
    · have e : (fun y => -v (Sum.inr y)) =
          pushField (𝓡 3) (𝓡 3) Φ fun x => sliceField c S.J (x, 1) := funext fun y =>
        neg_neg (pushField (𝓡 3) (𝓡 3) Φ (fun x => sliceField c S.J (x, 1)) y)
      exact RestrictsTo.eq_of_restrictsTo ⟨hs'.1, S, rfl, _, _, e ▸ h1', rfl⟩ hs'
  · let Q : W.carrier → EuclideanSpace ℝ (Fin 4) → Prop := fun x u =>
      IsOutwardPointing (𝓡∂ 4) x (S.J x u)
    rintro (x | y)
    · refine (congrArg₂ Q (hin x) ?_).mpr
        (isOutwardPointing_sliceField_zero hc hd (hb0 x) (S.J_J (hP (hb0 x))))
      rw [← mfderiv_comp_inl, Sum.elim_comp_inl, e0]
      rfl
    · obtain ⟨x, rfl⟩ := Φ.surjective y
      refine (congrArg₂ Q (hout x) ?_).mpr
        (isOutwardPointing_sliceField_one hc hd (hb1 x) (S.J_J (hP (hb1 x))))
      rw [← mfderiv_comp_inr, Sum.elim_comp_inr,
        ← show W.outEnd ∘ Φ = fun x => c (x, 1) from funext hout]
      refine Eq.trans (congrArg (mfderiv (𝓡 3) (𝓡∂ 4) W.outEnd (Φ x)) ?_) (mfderiv_comp_apply x
        (W.contMDiff_outEnd.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) x) _).symm
      rw [map_neg]
      exact congrArg Neg.neg (pushField_diffeomorph_apply Φ (fun x => sliceField c S.J (x, 1)) x)

end FloerAnalysis

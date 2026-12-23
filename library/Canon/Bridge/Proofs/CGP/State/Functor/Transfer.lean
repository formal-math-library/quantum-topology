/-
What the transfer of monoidality asks of the isomorphisms of total spaces.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.Graded
import Canon.Bridge.Proofs.CGP.State.MultidegreeTransfer

/-!
# The isomorphisms of total spaces in the form of the transfer

The isomorphisms of the graded spaces with those of the translations negate the degree and, when
the translation negates degree shifts, the multidegrees.

## Main results

* `CGP.IsMonoidalTranslation.exists_totalEquiv_lof`,
  `CGP.IsMonoidalTranslation.map_gradedMultidegreePart_totalEquiv`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace CGP.IsMonoidalTranslation

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther} {P : Canon.StatePairing r}
  (hF : IsMonoidalTranslation F) (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r)
  {J : ∀ k : ℤ, Canon.DecoratedCobordism (sphere r k).toOther
    (Canon.DecoratedSurface.gradingSphere r (-k))}
  (hJ : ∀ (k : ℤ) (B : Canon.DecoratedSurface r),
    ∃ g : Canon.decoratedStateSpace P (B.disjointUnion (sphere r k).toOther) ≃ₗ[ℂ]
        Canon.decoratedStateSpace P
          (B.disjointUnion (Canon.DecoratedSurface.gradingSphere r (-k))),
      Canon.IsStateSpaceMap P (B.identityCylinder.disjointSum (J k)) g.toLinearMap)
  {S : DecoratedSurface r}

/-- The isomorphism of total spaces negates the degree. -/
theorem exists_totalEquiv_lof (m : ℤ) (x : StateSpace r (S.sum (sphere r (-m)))) :
    ∃ z, hF.totalEquiv hP hr hJ S
        (DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m x) =
      DirectSum.lof ℂ ℤ _ (-m) z :=
  ⟨_, hF.totalEquiv_lof hP hr hJ m x⟩

/-- The isomorphisms of total spaces negate multidegrees when the translation negates the shifts
of fillings by degrees. -/
theorem map_gradedMultidegreePart_totalEquiv
    (hshift : ∀ {E U : DecoratedSurface r} [IsEmpty E.surface.carrier]
      (φ : Fin U.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (M : DecoratedCobordism E U),
      (Translation.state F (M.degreeShift φ)).IsDiffeomorphic
        ((Translation.state F M).degreeShift fun i => -φ i))
    (k : Fin S.numComponentsB → ℤ) (m : ℤ) (hm : ∑ i, k i = m) :
    (gradedMultidegreePart S k m hm).map ((hF.totalEquiv hP hr hJ S).toLinearMap ∘ₗ
        DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m) =
      Canon.gradedMultidegreePart P S.toOther fun i => -k i := by
  have hZ := Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr
  have h := map_gradedMultidegreePart_eq_of_adaptor
    Canon.DecoratedCobordism.exists_isComposite (fun _ _ _ _ h h' => h.isDiffeomorphic h')
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ => Canon.DecoratedCobordism.IsComposite.isDiffeomorphic_assoc
      (fun h h' => h.isDiffeomorphic h') h₁ h₂ h₃ h₄)
    hP hZ (S := S) (k := k) (m := m) (m' := -m) rfl
    (e₀ := hF.toIsTranslation.equiv hP hr _)
    (Φ := fun M => haveI := M.1.2; Translation.state F M.2)
    (fun E hE W => haveI := hE; hF.toIsTranslation.equiv_mk hP hr W)
    (fun φ M => have := M.1.2; hP.vector_eq_of_isDiffeomorphic hZ (hshift φ M.2))
    (hP.exists_isStateSpaceMap_relabel_equiv hr
      (S.toOtherSum (sphere r (-m)))).choose_spec.2
    (J (-m)) (hJ (-m) S.toOther).choose_spec hm
  refine (congrArg (fun f => (gradedMultidegreePart S k m hm).map f) ?_).trans h
  exact LinearMap.ext fun x => hF.totalEquiv_lof hP hr hJ m x

end CGP.IsMonoidalTranslation

end

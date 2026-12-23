/-
Degree shifts passing through a decorated cobordism.
-/
import Canon.CGP.Cylinder
import Canon.Lemmas.CGP.DegreeShiftGluing

/-!
# Degree shifts passing through a gluing

The degree shift of the second of two glued cobordisms shifts the gluing.  If a function on the
manifold of the second cobordism which is constant on path components is `θ` at the base points of
its incoming end and `η` at those of its outgoing end, then the incoming shift by `-θ` is the
degree shift by `η`, so that the shift by `θ` of the first cobordism comes out of the gluing as
the shift by `η`.  For a mapping cylinder of `f` the function `η` is `θ` read through `f⁻¹`, and
for a disjoint union the two functions are given on the two pieces.

## Main results

* `CGP.DecoratedCobordism.IsGluing.degreeShift_right`: a shift of the second cobordism shifts
  the gluing.
* `CGP.DecoratedCobordism.IsGluing.degreeShift_slide`: a shift passing through a gluing.
* `CGP.DecoratedCobordism.IsMappingCylinder.exists_joinedConstant`,
  `CGP.DecoratedCobordism.IsDisjointUnion.exists_joinedConstant`: the functions for mapping
  cylinders and for disjoint unions.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' S'' : DecoratedSurface r}

/-- The shift of the second cobordism of a gluing shifts the gluing. -/
theorem IsGluing.degreeShift_right {M : DecoratedCobordism S S'} {N : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (h : M.IsGluing N X)
    (η : Fin S''.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    M.IsGluing (N.degreeShift η) (X.degreeShift η) := by
  obtain ⟨j₁, j₂, hj, hsupp, hfig, hsq, ⟨c, ⟨ι₁, hι₁, hv₁, hm₁⟩, ⟨ι₂, hι₂, hv₂, hm₂⟩,
    ⟨ι, hι, hv, hm⟩⟩, hw⟩ := h
  refine ⟨j₁, j₂, hj, hsupp, hfig, hsq, ?_, hw⟩
  have hBfin : ∀ x y : (X.graph.basePoints ∪
      Subtype.val ⁻¹' ((j₁ ∘ M.toBordismB.outEnd) '' range S'.base) :
      Set ↥(X.graph.support)ᶜ), Joined x y → x = y := by
    intro x y hxy
    have hfin : (X.graph.basePoints ∪
        Subtype.val ⁻¹' ((j₁ ∘ M.toBordismB.outEnd) '' range S'.base) :
        Set ↥(X.graph.support)ᶜ).Finite :=
      ((((finite_range S.base).image _).union ((finite_range S''.base).image _)).preimage
        Subtype.val_injective.injOn).union
        (((finite_range S'.base).image _).preimage Subtype.val_injective.injOn)
    have := finite_coe_iff.2 hfin
    exact eq_of_joined_of_totallyDisconnectedSpace x y hxy
  have hout : ∀ y, j₂ (N.toBordismB.outEnd y) = X.toBordismB.outEnd y := fun y => by
    obtain ⟨ε, hε, hout⟩ := hj.exists_outCollar
    exact hout (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using hε)
  have hnot : ∀ (z : ↥(X.graph.support)ᶜ) (w : M.toBordismB.carrier),
      (z : X.toBordismB.carrier) = j₁ w → X.outFunction η z = 0 := by
    refine fun z w hz => X.outFunction_of_not_exists η ?_
    rintro ⟨y, hy⟩
    rw [← hout, hz] at hy
    obtain ⟨x, -, hx⟩ := (hj.eq_iff _ _).1 hy.symm
    exact Set.disjoint_left.1 N.toBordismB.disjoint_range ⟨_, rfl⟩ ⟨_, hx⟩
  refine ⟨c + relativeCohomology.coboundaryClass ℤ hBfin (X.outFunction η),
    ⟨ι₁, hι₁, hv₁, ?_⟩, ⟨ι₂, hι₂, hv₂, ?_⟩, ⟨ι, hι, hv, ?_⟩⟩
  · refine (map_add _ _ _).trans ((congrArg₂ (· + ·) hm₁
      ((relativeCohomology.map_coboundaryClass ℤ M.graph.eq_of_joined_basePoints _ _ _ _).trans
        ((relativeCohomology.coboundaryClass_congr ℤ _ (g' := fun _ => 0) ?_).trans
          (relativeCohomology.coboundaryClass_eq_zero ℤ _ fun _ _ _ => rfl)))).trans (add_zero _))
    exact fun x _ => hnot _ x.1 (hv₁ x)
  · refine (map_add _ _ _).trans (congrArg₂ (· + ·) hm₂
      ((relativeCohomology.map_coboundaryClass ℤ N.graph.eq_of_joined_basePoints _ _ _ _).trans
        (relativeCohomology.coboundaryClass_congr ℤ _ ?_)))
    rintro x (⟨y, -, hy⟩ | ⟨y, -, hy⟩)
    · show X.outFunction η (ι₂ x) = _
      rw [N.outFunction_inEnd η hy,
        hnot _ (M.toBordismB.outEnd y) (by
          rw [hv₂, ← hy]; exact ((hj.eq_iff _ _).2 ⟨_, rfl, rfl⟩).symm)]
    · show X.outFunction η (ι₂ x) = _
      rw [N.outFunction_outEnd η hy,
        X.outFunction_outEnd η (y := y) (by rw [hv₂, ← hy, hout])]
  · refine (map_add _ _ _).trans (congrArg₂ (· + ·) hm
      ((relativeCohomology.map_coboundaryClass ℤ X.graph.eq_of_joined_basePoints _ _ _ _).trans
        (relativeCohomology.coboundaryClass_congr ℤ _ ?_)))
    intro x _
    exact congrArg (X.outFunction η) (Subtype.ext (hv x))

/-- If a function constant on path components is `θ` at the base points of the incoming end and
`η` at those of the outgoing end, the incoming shift by `-θ` is the degree shift by `η`. -/
theorem inShift_neg_eq_degreeShift (N : DecoratedCobordism S' S'')
    (θ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (η : Fin S''.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {g : N.toBordismB.carrier → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : ∀ x y, Joined x y → g x = g y) (hin : ∀ i, g (N.toBordismB.inEnd (S'.base i)) = θ i)
    (hout : ∀ i, g (N.toBordismB.outEnd (S''.base i)) = η i) :
    N.inShift (-θ) = N.degreeShift η := by
  have e : relativeCohomology.coboundaryClass ℤ N.graph.eq_of_joined_basePoints
      (N.inFunction (-θ)) = N.shiftClass η := by
    rw [shiftClass, relativeCohomology.coboundaryClass_congr ℤ N.graph.eq_of_joined_basePoints
      (g' := N.outFunction η + fun x => -g x.1) (g := N.inFunction (-θ)),
      relativeCohomology.coboundaryClass_add,
      relativeCohomology.coboundaryClass_eq_zero ℤ _ (g := fun x : ↥(N.graph.support)ᶜ => -g x.1)
        (fun x y h => congrArg Neg.neg (hg _ _ (h.map continuous_subtype_val))), add_zero]
    rintro x (⟨_, ⟨i, rfl⟩, hy⟩ | ⟨_, ⟨i, rfl⟩, hy⟩)
    · rw [Pi.add_apply, N.inFunction_inEnd _ hy, N.outFunction_inEnd η hy, ← hy, hin,
        S'.componentIndex_base, Pi.neg_apply, zero_add]
    · rw [Pi.add_apply, N.inFunction_outEnd _ hy, N.outFunction_outEnd η hy, ← hy, hout,
        S''.componentIndex_base, add_neg_cancel]
  simp only [inShift, degreeShift, e]

/-- **A shift passes through a gluing.**  If a function constant on path components of the second
cobordism is `θ` at the incoming and `η` at the outgoing base points, the shift by `θ` of the
first cobordism glued with the second is the shift by `η` of the gluing. -/
theorem IsGluing.degreeShift_slide {M : DecoratedCobordism S S'} {N : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (h : M.IsGluing N X)
    (θ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (η : Fin S''.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {g : N.toBordismB.carrier → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : ∀ x y, Joined x y → g x = g y) (hin : ∀ i, g (N.toBordismB.inEnd (S'.base i)) = θ i)
    (hout : ∀ i, g (N.toBordismB.outEnd (S''.base i)) = η i) :
    (M.degreeShift θ).IsGluing N (X.degreeShift η) := by
  rw [isGluing_degreeShift_iff, inShift_neg_eq_degreeShift N θ η hg hin hout]
  exact h.degreeShift_right η

/-- On a mapping cylinder of `f` a function constant on path components takes given values `θ`
at the incoming base points, and the values of `θ` read through `f⁻¹` at the outgoing ones. -/
theorem IsMappingCylinder.exists_joinedConstant
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (hM : M.IsMappingCylinder f)
    (θ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ g : M.toBordismB.carrier → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∀ x y, Joined x y → g x = g y) ∧ (∀ i, g (M.toBordismB.inEnd (S.base i)) = θ i) ∧
        ∀ i, g (M.toBordismB.outEnd (S'.base i)) =
          θ (S.componentIndex (f.symm (S'.base i))) := by
  obtain ⟨ψ, hψ, -, -, -⟩ := hM
  obtain ⟨-, ε, hε, hin, hout⟩ := hψ
  refine ⟨fun x => θ (S.componentIndex (f.symm (ψ x).2)), fun x y h => ?_, fun i => ?_,
    fun i => ?_⟩
  · exact congrArg θ (S.componentIndex_eq_of_joined
      (h.map (f.symm.continuous.comp (continuous_snd.comp ψ.continuous))))
  · have h : (ψ (M.toBordismB.inEnd (S.base i))).2 = f (S.base i) :=
      (hin (Manifold.halfLineMk 0, S.base i) (by simpa [Manifold.halfLineMk] using hε)).2
    simp only [h, Diffeomorph.symm_apply_apply, S.componentIndex_base]
  · have h : (ψ (M.toBordismB.outEnd (S'.base i))).2 = S'.base i :=
      (hout (Manifold.halfLineMk 0, S'.base i) (by simpa [Manifold.halfLineMk] using hε)).2
    simp only [h]

/-- On a disjoint union of decorated cobordisms functions constant on path components of the two
pieces give one on the union. -/
theorem IsDisjointUnion.exists_joinedConstant {T T' : DecoratedSurface r}
    {M : DecoratedCobordism S S'} {N : DecoratedCobordism T T'}
    {X : DecoratedCobordism (S.sum T) (S'.sum T')} (h : M.IsDisjointUnion N X)
    {g₁ : M.toBordismB.carrier → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h₁ : ∀ x y, Joined x y → g₁ x = g₁ y)
    {g₂ : N.toBordismB.carrier → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h₂ : ∀ x y, Joined x y → g₂ x = g₂ y) :
    ∃ g : X.toBordismB.carrier → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∀ x y, Joined x y → g x = g y) ∧
      (∀ i, g (X.toBordismB.inEnd ((S.sum T).base i)) =
        Fin.append (fun i => g₁ (M.toBordismB.inEnd (S.base i)))
          (fun i => g₂ (N.toBordismB.inEnd (T.base i))) i) ∧
      ∀ i, g (X.toBordismB.outEnd ((S'.sum T').base i)) =
        Fin.append (fun i => g₁ (M.toBordismB.outEnd (S'.base i)))
          (fun i => g₂ (N.toBordismB.outEnd (T'.base i))) i := by
  obtain ⟨ψ, hψ, -⟩ := h
  obtain ⟨-, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := hψ
  have hinEnd : ∀ x, ψ ((M.toBordismB.sum N.toBordismB).inEnd x) = X.toBordismB.inEnd x :=
    fun x => hin (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk] using hε)
  have houtEnd : ∀ x, ψ ((M.toBordismB.sum N.toBordismB).outEnd x) = X.toBordismB.outEnd x :=
    fun x => hout (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk] using hδ)
  refine ⟨fun x => Sum.elim g₁ g₂ (ψ.symm x), fun x y hxy => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨γ⟩ := hxy.map ψ.symm.continuous
    have hside : (ψ.symm x).isLeft = (ψ.symm y).isLeft := by
      have hc : Continuous fun t => (γ t).isLeft :=
        Continuous.comp (g := Sum.isLeft)
          (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩) γ.continuous
      simpa using PreconnectedSpace.constant inferInstance hc (x := (0 : unitInterval)) (y := 1)
    rcases hs : ψ.symm x with a | b <;> rcases ht : ψ.symm y with a' | b' <;>
      simp only [hs, ht, Sum.isLeft_inl, Sum.isLeft_inr, Bool.false_eq_true,
        Bool.true_eq_false] at hside
    · have hc : Continuous (Sum.elim id (fun _ => a) :
          M.toBordismB.carrier ⊕ N.toBordismB.carrier → M.toBordismB.carrier) :=
        continuous_id.sumElim continuous_const
      have hj : Joined (ψ.symm x) (ψ.symm y) := ⟨γ⟩
      rw [hs, ht] at hj
      simp only [hs, ht, Sum.elim_inl]
      exact h₁ _ _ (hj.map hc)
    · have hc : Continuous (Sum.elim (fun _ => b) id :
          M.toBordismB.carrier ⊕ N.toBordismB.carrier → N.toBordismB.carrier) :=
        continuous_const.sumElim continuous_id
      have hj : Joined (ψ.symm x) (ψ.symm y) := ⟨γ⟩
      rw [hs, ht] at hj
      simp only [hs, ht, Sum.elim_inr]
      exact h₂ _ _ (hj.map hc)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, show (S.sum T).base (Fin.castAdd _ i) = Sum.inl (S.base i) from
        DecoratedSurface.sumBase_castAdd _ _ _]
      erw [← hinEnd]
      exact congrArg (Sum.elim g₁ g₂) (ψ.symm_apply_apply _)
    · rw [Fin.append_right, show (S.sum T).base (Fin.natAdd _ i) = Sum.inr (T.base i) from
        DecoratedSurface.sumBase_natAdd _ _ _]
      erw [← hinEnd]
      exact congrArg (Sum.elim g₁ g₂) (ψ.symm_apply_apply _)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, show (S'.sum T').base (Fin.castAdd _ i) = Sum.inl (S'.base i) from
        DecoratedSurface.sumBase_castAdd _ _ _]
      erw [← houtEnd]
      exact congrArg (Sum.elim g₁ g₂) (ψ.symm_apply_apply _)
    · rw [Fin.append_right, show (S'.sum T').base (Fin.natAdd _ i) = Sum.inr (T'.base i) from
        DecoratedSurface.sumBase_natAdd _ _ _]
      erw [← houtEnd]
      exact congrArg (Sum.elim g₁ g₂) (ψ.symm_apply_apply _)

end CGP.DecoratedCobordism

import Canon.AlgebraicTopology.TQFT.Spin.StateSpaces

open scoped Manifold ContDiff

noncomputable section

namespace StateSpacesSanity

/-- The empty closed oriented surface. -/
def emptySurface : ClosedOrientedManifold.{0} 2 :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) PEmpty := ChartedSpace.empty _ _
  { carrier := PEmpty, orientation := ⟨isEmptyElim, isEmptyElim⟩ }

/-- Degenerate: the empty closed spin surface (empty spin cover). -/
def emptySpinSurface : ClosedSpinSurface.{0} where
  surface := emptySurface
  cover := PEmpty
  proj := isEmptyElim
  isSpinStructure :=
    { isCoveringMap := fun b ↦ PEmpty.elim b.1.proj
      card_fiber := fun b ↦ PEmpty.elim b.1.proj
      finrank_eq_two := finrank_euclideanSpace_fin
      isConnected_fiber := fun x ↦ PEmpty.elim x }

/-- Degenerate: closed spin surfaces include the empty one. Fails if `ClosedSpinSurface` asks
for a connected (or nonempty) surface, which would make the axiom `H_∅ = ℂ` vacuous.
Catalogue: qt-def-hilbert-space-of-a-topological-spin-theory-associated-to-a-s. -/
theorem isEmpty_emptySpinSurface : IsEmpty emptySpinSurface.surface :=
  inferInstanceAs (IsEmpty PEmpty)

/-- Degenerate: the constant theory `H_{Σ,α} = ℂ` with identity transports. -/
def trivialSpinStateSpaces : SpinStateSpaces.{0} where
  space _ := ℂ
  normedAddCommGroup _ := inferInstanceAs (NormedAddCommGroup ℂ)
  innerProductSpace _ := inferInstanceAs (InnerProductSpace ℂ ℂ)
  finiteDimensional _ := inferInstanceAs (FiniteDimensional ℂ ℂ)
  finrank_of_isEmpty _ _ := Module.finrank_self ℂ
  transport _ _ _ _ := LinearIsometryEquiv.refl ℂ ℂ
  transport_refl _ _ _ := rfl
  transport_trans := by intros; rfl

/-- Degenerate: the axioms are satisfiable (by `Σ ↦ ℂ`). Fails if the empty surface is given
the zero space, or any law the constant theory breaks.
Catalogue: qt-def-hilbert-space-of-a-topological-spin-theory-associated-to-a-s. -/
theorem nonempty_spinStateSpaces : Nonempty SpinStateSpaces.{0} := ⟨trivialSpinStateSpaces⟩

/-- Non-instance: no spin theory is zero on every closed spin surface (the empty surface gets
`ℂ`). Fails if `H_∅` is the zero space, or if the empty surface is not a closed spin surface.
Catalogue: qt-def-hilbert-space-of-a-topological-spin-theory-associated-to-a-s. -/
theorem not_forall_finrank_eq_zero (Z : SpinStateSpaces.{0}) :
    ¬ ∀ S, Module.finrank ℂ (Z.space S) = 0 := fun h ↦ by
  have := Z.finrank_of_isEmpty emptySpinSurface isEmpty_emptySpinSurface
  rw [h] at this
  exact zero_ne_one this

/-- The transport of a spin theory depends only on the pair `(f, f')`. -/
theorem transport_congr (Z : SpinStateSpaces.{0}) {S S' : ClosedSpinSurface.{0}}
    {f₁ f₂ : S.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'.surface} {f₁' f₂' : S.cover ≃ₜ S'.cover} (hf : f₁ = f₂)
    (hf' : f₁' = f₂') (h₁ ho₁ h₂ ho₂) :
    Z.transport f₁ f₁' h₁ ho₁ = Z.transport f₂ f₂' h₂ ho₂ := by
  subst hf hf'
  rfl

/-- Characterisation (the `ℤ/2`-grading `(-1)^F`): a deck involution `τ` of the spin cover over
the identity acts by a unitary involution, `(transport (id, τ))² = 1`. Fails if `transport` is not
functorial (`transport_refl` or `transport_trans` dropped).
Catalogue: qt-def-hilbert-space-of-a-topological-spin-theory-associated-to-a-s. -/
theorem transport_deck_trans_self (Z : SpinStateSpaces.{0}) (S : ClosedSpinSurface.{0})
    (τ : S.cover ≃ₜ S.cover) (hτ : τ.trans τ = Homeomorph.refl _)
    (h : ∀ q, (S.proj (τ q)).1 =
      tangentMap (𝓡 2) (𝓡 2) (Diffeomorph.refl (𝓡 2) S.surface ∞) (S.proj q))
    (ho : S.surface.orientation.IsPreservedBy S.surface.orientation
      (Diffeomorph.refl (𝓡 2) S.surface ∞)) :
    (Z.transport _ τ h ho).trans (Z.transport _ τ h ho) = LinearIsometryEquiv.refl ℂ _ := by
  have hrefl : (Diffeomorph.refl (𝓡 2) S.surface ∞).trans (Diffeomorph.refl (𝓡 2) S.surface ∞) =
      Diffeomorph.refl (𝓡 2) S.surface ∞ := Diffeomorph.ext fun _ ↦ rfl
  have ht (v : TangentBundle (𝓡 2) S.surface) :
      tangentMap (𝓡 2) (𝓡 2) (Diffeomorph.refl (𝓡 2) S.surface ∞) v = v := by
    rw [Diffeomorph.coe_refl, tangentMap_id]
    rfl
  have h' : ∀ q, (S.proj ((τ.trans τ) q)).1 = tangentMap (𝓡 2) (𝓡 2)
      ((Diffeomorph.refl (𝓡 2) S.surface ∞).trans (Diffeomorph.refl (𝓡 2) S.surface ∞))
        (S.proj q) := fun q ↦ by
    rw [Homeomorph.trans_apply, h, ht, h, ht, hrefl, ht]
  have ho' : S.surface.orientation.IsPreservedBy S.surface.orientation
      ((Diffeomorph.refl (𝓡 2) S.surface ∞).trans (Diffeomorph.refl (𝓡 2) S.surface ∞)) := by
    rw [hrefl]
    exact ho
  have h₀ : ∀ q, (S.proj (Homeomorph.refl S.cover q)).1 =
      tangentMap (𝓡 2) (𝓡 2) (Diffeomorph.refl (𝓡 2) S.surface ∞) (S.proj q) := fun q ↦ by
    rw [ht]
    rfl
  rw [← Z.transport_trans _ _ _ _ h ho h ho h' ho', transport_congr Z hrefl hτ h' ho' h₀ ho,
    Z.transport_refl]

end StateSpacesSanity

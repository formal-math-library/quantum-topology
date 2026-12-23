/-
The normalised trace of a graph knot of a closed surface as the trace of an operator.
-/
import Canon.Bridge.Proofs.QuantumRep.SurfaceGroupImage
import Canon.Lemmas.CyclicExpansion.Proofs.SurfaceTrace.GraphKnot
import Canon.Lemmas.CyclicExpansion.Proofs.SurfaceTrace.SliceOperator

/-!
# The operator of a loop on a closed surface

The operator that follows the push of a point along a loop of the standard surface is carried to
every closed surface of the same genus.  The graph knot may run over a loop conjugate to the given
one along a path.

## Main results

* `Canon.QuantumRep.exists_loopOperator`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumRep

open StandardSurface HandlebodyProfile MarkedTransport

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- **The operator of a loop.**  Let a closed surface have a point of an even colour and a graph
knot over a conjugate of an element `γ` of the fundamental group.  The operators of the surface with
the point act on a non-zero space of finite dimension, on which only diagonal operators commute with
them, and there an operator follows the diffeomorphisms pushing the point along `γ`.  Its
determinant is a root of unity, and its trace is the dimension of the state space times the
normalised trace of the graph knot. -/
theorem exists_loopOperator {o : ManifoldOrientation (𝓡 2) M} {g r : ℕ} {A : ℂˣ} (hg : 2 ≤ g)
    (hM : IsSurfaceOfType g 0 M) (hr : 3 ≤ r) (hA : IsPrimitiveRoot A (4 * r))
    (n : suTwoColours (orderOf (A ^ 4))) (hn : Even (n : ℕ)) {x₀ x₁ : M} (q : Path x₀ x₁)
    {γ : FundamentalGroup M x₀} {L : FramedLink ((𝓡 2).prod (𝓡 1)) (M × Circle)}
    (hL : IsGraphKnot x₁ (FundamentalGroup.fundamentalGroupMulEquivOfPath q γ) L)
    {N : ClosedOrientedManifold 3} (e : (M × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    {himm : ∀ x, Function.Injective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) e x)} {D : LinkDiagram}
    {S : Finset D.Component}
    (hD : N.IsLinkPresentedBy (L.map e.contMDiff e.injective himm) D S)
    (he : IsOrientationPreserving (o.prod TQFT.circleOrientation) N.orientation e) {t : ℂ}
    (ht : D.IsNormalisedTrace S (n + 1) (2 * r) A t) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (_ : Nontrivial W)
      (α : ColouredOperatorAlgebra o ℂ A (P := {x₀}) (fun _ => n) →ₐ[ℂ] Module.End ℂ W)
      (T : Module.End ℂ W),
      (∃ (ι : Type) (b : Module.Basis ι ℂ W), ∀ Z : Module.End ℂ W, (∀ x, Commute Z (α x)) →
        ∀ i, ∃ z : ℂ, Z (b i) = z • b i) ∧
      IsOfFinOrder (LinearMap.det T) ∧
      t = LinearMap.trace ℂ W T / Module.finrank ℂ (bhmvStateSpace ℂ A [g]) ∧
      ∀ (f : markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)) (φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M),
        IsPointPush x₀ γ φ → (∀ x, (f : M ≃ₜ M) x = φ x) → ∀ x,
          α (colouredQuantumRepresentation o ℂ A (fun _ => n)
            ⟨MappingClassGroup.mk _ _ f, fun _ => rfl⟩ x) * T = T * α x := by
  obtain ⟨Θ, hΘ, hQ⟩ := exists_diffeomorph_standardSurface_image_eq o hM
    (P := {x₁}) (Q := {base g}) rfl
  have hx₁ : Θ.symm x₁ = base g := by
    have h : Θ (base g) = x₁ := by simpa using hQ
    rw [← h, Θ.symm_apply_apply]
  have hΘs := isOrientationPreserving_symm Θ hΘ
  obtain ⟨Ψ, hx, hΨ, hmap⟩ := QuantumRep.exists_diffeomorph_mapOfEq_eq o q
  let Φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g := Ψ.trans Θ.symm
  have hΦ : IsOrientationPreserving o (StandardCollar.orientation g) Φ :=
    hΘs.comp hΨ (Θ.symm.mdifferentiable (by simp)) (Ψ.mdifferentiable (by simp))
  have hΦx : Φ x₀ = base g := (congrArg Θ.symm hx).trans hx₁
  have hs : Φ '' (({x₀} : Finset M) : Set M) = (({base g} : Finset (Surface g)) : Set _) := by
    simp [hΦx]
  obtain ⟨e', L', he', hL', hLe⟩ := hL.exists_map e he Θ.symm hΘ hx₁
  obtain ⟨ι, _, b, hb⟩ := exists_diagonalBasis hg hr hA hn
  obtain ⟨T, hT, htr, hpush⟩ := exists_sliceOperator hg hr hA hn hL' e' (hLe ▸ hD) he' ht
  refine ⟨BHMVPlanar.petalSlice A g n, inferInstance, inferInstance, .of_basis b,
    nontrivial_petalSlice (by omega) hn (colour_add_two_le (by omega) hA n) hr hA,
    (sliceAction (two_pos.trans_le hg) n).comp (colouredMap Φ hΦ hs ℂ A (fun _ _ => rfl)), T,
    ⟨ι, b, fun Z hZ => hb Z fun y => ?_⟩, hT, htr, fun f φ hφ hf x => ?_⟩
  · obtain ⟨x, rfl⟩ := colouredMap_surjective Φ hΦ hs ℂ A (c := fun _ => n) (c' := fun _ => n)
      (fun _ _ => rfl) y
    exact hZ x
  · have hγ : FundamentalGroup.mapOfEq ⟨Φ, Φ.continuous⟩ hΦx γ =
        FundamentalGroup.mapOfEq ⟨Θ.symm, Θ.symm.continuous⟩ hx₁
          (FundamentalGroup.fundamentalGroupMulEquivOfPath q γ) := by
      subst hx
      rw [← hmap]
      simp only [FundamentalGroup.mapOfEq_apply]
      induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
      rfl
    have h' := (hpush (markedEquiv Φ hΦ hs f) (Φ.symm.trans (φ.trans Φ)) (hγ ▸ hφ.conj Φ hΦx)
      fun y => congrArg Φ (hf (Φ.symm y))).2 (colouredMap Φ hΦ hs ℂ A (fun _ _ => rfl) x)
    exact (congrArg (sliceAction (two_pos.trans_le hg) n · * T)
      (colouredQuantumRepresentation_classEquiv Φ hΦ hs ℂ A (fun _ _ => rfl) (fun _ => rfl)
        (fun _ => rfl) x).symm).trans h'

end Canon.QuantumRep

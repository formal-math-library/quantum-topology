/-
The quantum field theory of Blanchet, Habegger, Masbaum and Vogel of `θ_p`: proof.
-/
import Canon.Export.TQFT.ExistsBHMVTQFTOf.Statements
import Canon.Lemmas.WRT.ExtendedValueTransport
import Canon.WRT.TQFT.Proofs

/-!
# The field theory of `θ_p`: proof

* `Export.exists_bhmv_tqft_of_proved`: the theorem, from `WRT.exists_tqft_proved`.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB

noncomputable section

namespace Export

/-- An admissible invariant takes a value of `θ_p` on every closed manifold with a link. -/
private theorem isExtendedValue {p : ℕ} {A : ℂˣ} {θ : LinkedClosedManifold → ℂ} {hp : 3 ≤ p}
    {hA : IsPrimitiveRoot (A : ℂ) (2 * p)} (h : IsAdmissibleInvariant p hp A hA θ)
    (W : LinkedClosedManifold) : WRT.IsExtendedValue p A W.2.2.1 W.2.2.2 (θ W) :=
  have := W.1.2
  have := W.2.1.2
  h.2 _ _ W.2.2.1 W.2.2.2

/-- The kernel of an admissible invariant is that of `θ_p` where the values of `θ_p` are
unique. -/
private theorem invariantKernel_eq_stateKernel {p : ℕ} {A : ℂˣ} {θ : LinkedClosedManifold → ℂ}
    {hp : 3 ≤ p} {hA : IsPrimitiveRoot (A : ℂ) (2 * p)} (h : IsAdmissibleInvariant p hp A hA θ)
    (hu : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      ∃! z : ℂ, WRT.IsExtendedValue p A X L z) :
    invariantKernel θ = WRT.stateKernel p A := by
  funext S
  have key : ∀ (E' : {E : ExtendedSurface // IsEmpty E.surface.carrier})
      (N : ExtendedBordismB S E'.1) (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
      (M : WRT.Filling S) (v : ℂ), IsInvariantGluedValue θ M N K v ↔
        WRT.IsGluedValue p A M.2.1 M.2.2 N K v := fun E' N K M v => by
    refine exists_congr fun X => exists_congr fun LX => exists_congr fun j₁ =>
      exists_congr fun j₂ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun hv => ?_⟩
    · rintro rfl
      exact isExtendedValue h ⟨M.1, E', X, LX⟩
    · have := M.1.2
      have := E'.2
      exact (hu _ _ X LX).unique (isExtendedValue h ⟨M.1, E', X, LX⟩) hv
  refine le_antisymm ?_ ?_ <;>
    refine le_iInf fun E' => le_iInf fun N => le_iInf fun K => le_iInf fun z =>
      iInf_le_of_le E' (iInf_le_of_le N (iInf_le_of_le K (iInf_le_of_le ⟨z.1, fun M => ?_⟩ le_rfl)))
  · simpa only [key] using z.2 M
  · simpa only [key] using z.2 M

/-- There is exactly one admissible invariant where the values of `θ_p` are unique. -/
private theorem existsUnique_isAdmissibleInvariant {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hu : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      ∃! z : ℂ, WRT.IsExtendedValue p A X L z) :
    ∃! θ : LinkedClosedManifold → ℂ, IsAdmissibleInvariant p hp A hA θ := by
  have hW (W : LinkedClosedManifold) : ∃! z, WRT.IsExtendedValue p A W.2.2.1 W.2.2.2 z :=
    have := W.1.2
    have := W.2.1.2
    hu _ _ W.2.2.1 W.2.2.2
  choose θ hθ using fun W => (hW W).exists
  refine ⟨θ, ⟨?_, fun _ _ _ _ X L => hθ (.of X L)⟩, fun θ' hθ' => funext fun W =>
    (hW W).unique (isExtendedValue hθ' W) (hθ W)⟩
  intro W W' h
  obtain ⟨hw, ψ, hψ, hL⟩ := h
  exact (hW W').unique ((hθ W).of_diffeomorph_closed W'.1.2 W'.2.1.2 ψ hψ hw hL) (hθ W')

/-- The class of a filling with a link in the quotient by a family of kernels. -/
private def kernelVector (k : ∀ S, Submodule ℂ (WRT.Filling S →₀ ℂ)) {S E : ExtendedSurface}
    [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) :
    (WRT.Filling S →₀ ℂ) ⧸ k S :=
  Submodule.Quotient.mk (Finsupp.single (⟨⟨E, inferInstance⟩, M, L⟩ : WRT.Filling S) 1)

/-- The field theory of `θ_p`, read on quotients by any kernels equal to those of `θ_p`. -/
private theorem fieldTheory_of_kernel {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (θ : LinkedClosedManifold → ℂ)
    (hθ : IsAdmissibleInvariant p hp A hA θ)
    (k : ∀ S, Submodule ℂ (WRT.Filling S →₀ ℂ)) (hk : k = WRT.stateKernel p A) :
      (∀ S : ExtendedSurface, Module.Finite ℂ (((WRT.Filling S →₀ ℂ) ⧸ k S))) ∧
      (∃ Z : ExtendedLinkTQFT (fun S => (WRT.Filling S →₀ ℂ) ⧸ k S),
        (∀ (S S' : ExtendedSurface) (W : ExtendedBordismB S S')
            (LW : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) (E : ExtendedSurface)
            [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
            (LM : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (X : ExtendedBordismB E S')
            (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
            (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
            (j₂ : W.toBordismB.carrier → X.toBordismB.carrier),
            M.IsGluing W X j₁ j₂ →
            (LX : Set X.toBordismB.carrier) =
              j₁ '' (LM : Set M.toBordismB.carrier) ∪ j₂ '' (LW : Set W.toBordismB.carrier) →
            Z.linkMap W LW (kernelVector k M LM) = kernelVector k X LX) ∧
        (∀ (S S' E E' : ExtendedSurface) [IsEmpty E.surface.carrier]
            [IsEmpty E'.surface.carrier] (M : ExtendedBordismB E S)
            (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (M' : ExtendedBordismB E' S')
            (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier)
            (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier),
            (L'' : Set (M.sum M').toBordismB.carrier) =
              Sum.inl '' (L : Set M.toBordismB.carrier) ∪
                Sum.inr '' (L' : Set M'.toBordismB.carrier) →
            Z.tensor S S' (kernelVector k M L ⊗ₜ[ℂ] kernelVector k M' L') =
              kernelVector k (M.sum M') L'') ∧
        ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier]
          (X : ExtendedBordismB E ExtendedSurface.empty)
          (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
          Z.unit (kernelVector k X L) = θ (LinkedClosedManifold.of X L)) ∧
      (∀ (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (H : ExtendedBordismB E S) (g : ℕ),
        Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g) →
        ∃ f : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ] ((WRT.Filling S →₀ ℂ) ⧸ k S),
          Function.Surjective f ∧
          ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier,
            f (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) = kernelVector k H L) ∧
      ∀ S : ExtendedSurface,
        ∃ B : ((WRT.Filling S →₀ ℂ) ⧸ k S) →ₗ[ℂ] ((WRT.Filling S →₀ ℂ) ⧸ k S) →ₗ⋆[ℂ] ℂ,
          ∀ (E₁ E₂ : ExtendedSurface) [IsEmpty E₁.surface.carrier] [IsEmpty E₂.surface.carrier]
            (M₁ : ExtendedBordismB E₁ S)
            (L₁ : Skein.FramedLink (𝓡∂ (2 + 1)) M₁.toBordismB.carrier)
            (M₂ : ExtendedBordismB E₂ S)
            (L₂ : Skein.FramedLink (𝓡∂ (2 + 1)) M₂.toBordismB.carrier)
            (X : ExtendedBordismB E₁ E₂) (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
            (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
            (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
            M₁.IsGluing M₂.reverse X j₁ j₂ →
            (L : Set X.toBordismB.carrier) =
              j₁ '' (L₁ : Set M₁.toBordismB.carrier) ∪ j₂ '' (L₂ : Set M₂.toBordismB.carrier) →
            B (kernelVector k M₁ L₁) (kernelVector k M₂ L₂) =
              θ (LinkedClosedManifold.of X L) := by
  subst hk
  obtain ⟨-, hfin, ⟨Z, hmap, htens, hunit⟩, hskein, hform⟩ :=
    WRT.exists_tqft_proved p hp A (IsPrimitiveRoot.coe_units_iff.1 hA).eq_orderOf.symm
  exact ⟨hfin, ⟨Z, hmap, htens, fun E _ X L =>
    hunit E X L _ (hθ.2 _ _ X L)⟩, hskein, fun S =>
      (hform S).imp fun B hB E₁ E₂ _ _ M₁ L₁ M₂ L₂ X L j₁ j₂ hg hL =>
        hB E₁ E₂ M₁ L₁ M₂ L₂ X L j₁ j₂ hg hL _ (hθ.2 _ _ X L)⟩

/-- The field theory of `θ_p`.

Route: the theorem of the older part of the library that assumes the surgery axiom
(`Canon.exists_bhmv_tqft_of`), taken in its form with the axiom proved
(`Canon.exists_bhmv_tqft_proved`, which discharges it by
`Canon.WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong`), as carried to extended bordisms by
`WRT.exists_tqft_proved`, and moved to the universal construction of the one admissible invariant;
so, as a departure, the surgery axiom is not supposed. -/
theorem exists_bhmv_tqft_of_proved (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    (∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
        (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
        ∃! z : ℂ, WRT.IsExtendedValue p A X L z) ∧
    (∃! θ : LinkedClosedManifold → ℂ, IsAdmissibleInvariant p hp A hA θ) ∧
    ∀ θ : LinkedClosedManifold → ℂ, IsAdmissibleInvariant p hp A hA θ →
      (∀ S : ExtendedSurface, Module.Finite ℂ (invariantSpace θ S)) ∧
      (∃ Z : ExtendedLinkTQFT (invariantSpace θ),
        (∀ (S S' : ExtendedSurface) (W : ExtendedBordismB S S')
            (LW : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) (E : ExtendedSurface)
            [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
            (LM : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (X : ExtendedBordismB E S')
            (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
            (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
            (j₂ : W.toBordismB.carrier → X.toBordismB.carrier),
            M.IsGluing W X j₁ j₂ →
            (LX : Set X.toBordismB.carrier) =
              j₁ '' (LM : Set M.toBordismB.carrier) ∪ j₂ '' (LW : Set W.toBordismB.carrier) →
            Z.linkMap W LW (invariantVector θ M LM) = invariantVector θ X LX) ∧
        (∀ (S S' E E' : ExtendedSurface) [IsEmpty E.surface.carrier]
            [IsEmpty E'.surface.carrier] (M : ExtendedBordismB E S)
            (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (M' : ExtendedBordismB E' S')
            (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier)
            (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier),
            (L'' : Set (M.sum M').toBordismB.carrier) =
              Sum.inl '' (L : Set M.toBordismB.carrier) ∪
                Sum.inr '' (L' : Set M'.toBordismB.carrier) →
            Z.tensor S S' (invariantVector θ M L ⊗ₜ[ℂ] invariantVector θ M' L') =
              invariantVector θ (M.sum M') L'') ∧
        ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier]
          (X : ExtendedBordismB E ExtendedSurface.empty)
          (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
          Z.unit (invariantVector θ X L) = θ (LinkedClosedManifold.of X L)) ∧
      (∀ (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (H : ExtendedBordismB E S) (g : ℕ),
        Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g) →
        ∃ f : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ] invariantSpace θ S,
          Function.Surjective f ∧
          ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier,
            f (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) = invariantVector θ H L) ∧
      ∀ S : ExtendedSurface,
        ∃ B : invariantSpace θ S →ₗ[ℂ] invariantSpace θ S →ₗ⋆[ℂ] ℂ,
          ∀ (E₁ E₂ : ExtendedSurface) [IsEmpty E₁.surface.carrier] [IsEmpty E₂.surface.carrier]
            (M₁ : ExtendedBordismB E₁ S)
            (L₁ : Skein.FramedLink (𝓡∂ (2 + 1)) M₁.toBordismB.carrier)
            (M₂ : ExtendedBordismB E₂ S)
            (L₂ : Skein.FramedLink (𝓡∂ (2 + 1)) M₂.toBordismB.carrier)
            (X : ExtendedBordismB E₁ E₂) (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
            (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
            (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
            M₁.IsGluing M₂.reverse X j₁ j₂ →
            (L : Set X.toBordismB.carrier) =
              j₁ '' (L₁ : Set M₁.toBordismB.carrier) ∪ j₂ '' (L₂ : Set M₂.toBordismB.carrier) →
            B (invariantVector θ M₁ L₁) (invariantVector θ M₂ L₂) =
              θ (LinkedClosedManifold.of X L) := by
  obtain ⟨huniq, -⟩ :=
    WRT.exists_tqft_proved p hp A (IsPrimitiveRoot.coe_units_iff.1 hA).eq_orderOf.symm
  refine ⟨huniq, existsUnique_isAdmissibleInvariant hp hA huniq, fun θ hθ => ?_⟩
  exact fieldTheory_of_kernel hp hA θ hθ _ (invariantKernel_eq_stateKernel hθ huniq)

end Export

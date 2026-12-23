import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Universal

/-!
# Pairing points for 𝕃-spectra
-/

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace ComplementaryLemmas

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

variable (X Y : GLPrespectrum 𝒰)

/-- The points `(p, x, y)` of `𝓛(2) ⋉ (X ∧ Y)` at a level. -/
def PairingPoint (W : 𝒰.indexingSet) : Type :=
  Σ V₁ V₂ : 𝒰.indexingSet, ThomPoint (sumSubspace V₁.1 V₂.1) W.1 × X.space V₁ × Y.space V₂

instance (W : 𝒰.indexingSet) : MulAction G (PairingPoint X Y W) where
  smul g t := ⟨t.1, t.2.1, t.2.2.1.sumConj g, X.act _ g t.2.2.2.1, Y.act _ g t.2.2.2.2⟩
  one_smul t := by
    obtain ⟨V₁, V₂, p, x, y⟩ := t
    exact congrArg (fun z => (⟨V₁, V₂, z⟩ : PairingPoint X Y W)) (Prod.ext
      (p.conj_one (hV := sumSubspace_invariant V₁ V₂) (hW := W.2.2))
        (Prod.ext (X.act_one _ x) (Y.act_one _ y)))
  mul_smul g h t := by
    obtain ⟨V₁, V₂, p, x, y⟩ := t
    exact congrArg (fun z => (⟨V₁, V₂, z⟩ : PairingPoint X Y W)) (Prod.ext
      (p.conj_mul (hV := sumSubspace_invariant V₁ V₂) (hW := W.2.2) g h)
        (Prod.ext (X.act_mul _ g h x) (Y.act_mul _ g h y)))

variable {X Y}

instance (V₁ V₂ : 𝒰.indexingSet) : FiniteDimensional ℝ (sumSubspace V₁.1 V₂.1) := by
  have := V₁.2.1
  have := V₂.2.1
  let f : sumSubspace V₁.1 V₂.1 →ₗ[ℝ] V₁.1 × V₂.1 :=
    { toFun := fun v => (⟨v.1 0, v.2.1⟩, ⟨v.1 1, v.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective f fun v w h => Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact congrArg (fun z => (z.1 : U)) h
  · exact congrArg (fun z => (z.2 : U)) h

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

end ComplementaryLemmas

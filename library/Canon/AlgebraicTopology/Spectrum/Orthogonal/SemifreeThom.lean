import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge

open Topology Filter
open scoped OnePoint

universe u

noncomputable section

namespace OrthogonalEmbeddingSpace

section Level

variable {V W W' : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {G : Type*} [Group G]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- `(φ, w) · g = (φ ∘ g, w)` is again a point of `ξ(V, W)`, with the same vector `w`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem precomp_coe (g : V ≃ₗᵢ[ℝ] V) (p : OrthogonalComplementBundle V W) :
    ∃ q : OrthogonalComplementBundle V W,
      precomp g (p : OrthogonalEmbeddingSpace V W) = q ∧ q.1.2 = p.1.2 :=
  ⟨_, rfl, rfl⟩

variable (W) in
/-- The orbit relation of `G` on the total space `ξ(V, W)`: `q = p · ρ(g)`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def complementOrbitRel (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (p q : OrthogonalComplementBundle V W) : Prop :=
  orbitRel W ρ (p : OrthogonalEmbeddingSpace V W) q

variable (W) in
/-- The total space `ξ(V, W)/G` of the complement bundle, as the quotient of `ξ(V, W)` by
`complementOrbitRel W ρ`: the orbits of `(φ, w) · g = (φ ∘ ρ(g), w)` on `ξ(V, W)`, with the
quotient topology. The fibre over the class `[φ]` is the complement `W − φ(V)`. For
`W = ℝ^{m+n}`, `V = ℝᵐ`, `G = O(m)` the base is `Gr_m(ℝ^{m+n})`.
Not claimed: local triviality over `L(V, W)/G`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
abbrev ComplementOrbit (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : Type u :=
  Quot (complementOrbitRel W ρ)

variable (W) in
/-- The Thom space of the complement bundle: the one-point compactification of the total space
`ξ(V, W)/G` (the base `L(V, W)/G` is compact), based at `∞`.
For compact Lie `G`, as in the source, the orbit space is Hausdorff. For `ρ` with a non-closed
image it need not be, and this is then a one-point compactification of a non-Hausdorff space.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
abbrev ComplementOrbitThom (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : Type u :=
  OnePoint (ComplementOrbit W ρ)

variable {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

/-- The length `‖w‖` of the vector of a point `[φ, w]` of `ξ(V, W)/G`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def ComplementOrbit.normVec : ComplementOrbit W ρ → ℝ :=
  Quot.lift (fun p => ‖p.1.2‖) fun p q ⟨g, hg⟩ => by
    obtain ⟨r, hr, hr2⟩ := precomp_coe (W := W) (ρ g) p
    rw [hr] at hg
    rw [OnePoint.coe_injective hg, hr2]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- `[φ, w] ↦ ‖w‖` is continuous on `ξ(V, W)/G`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem ComplementOrbit.continuous_normVec :
    Continuous (ComplementOrbit.normVec (W := W) (ρ := ρ)) :=
  continuous_quot_lift _ (continuous_snd.comp continuous_subtype_val).norm

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The class map `O(V, W) → Th(ξ(V, W)/G)` does not see the action of `G`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem map_mk_precomp (g : G) (x : OrthogonalEmbeddingSpace V W) :
    OnePoint.map (Quot.mk (complementOrbitRel W ρ)) (precomp (ρ g) x) =
      OnePoint.map (Quot.mk (complementOrbitRel W ρ)) x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe p =>
    obtain ⟨r, hr, -⟩ := precomp_coe (W := W) (ρ g) p
    rw [hr]
    exact congrArg OnePoint.some (Quot.sound ⟨g, hr.symm⟩).symm

/-- The map `O(V, W)/G → Th(ξ(V, W)/G)`, `[φ, w] ↦ [φ, w]`, `[∞] ↦ ∞`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def toComplementOrbitThom : SemifreeLevel W ρ → ComplementOrbitThom W ρ :=
  Quot.lift (OnePoint.map (Quot.mk _)) fun x _ ⟨g, hg⟩ => by
    subst hg
    exact (map_mk_precomp g x).symm

/-- The map `ξ(V, W)/G → O(V, W)/G`, `[φ, w] ↦ [φ, w]`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def ComplementOrbit.toLevel : ComplementOrbit W ρ → SemifreeLevel W ρ :=
  Quot.lift (fun p => Quot.mk _ (p : OrthogonalEmbeddingSpace V W)) fun _ _ h => Quot.sound h

/-- The inverse map `Th(ξ(V, W)/G) → O(V, W)/G`, `∞ ↦ [∞]`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def ofComplementOrbitThom (z : ComplementOrbitThom W ρ) : SemifreeLevel W ρ :=
  z.elim (SemifreeLevel.base W ρ) ComplementOrbit.toLevel

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- `[φ, w] ↦ [φ, w]`, `ξ(V, W)/G → O(V, W)/G`, is continuous.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem ComplementOrbit.continuous_toLevel :
    Continuous (ComplementOrbit.toLevel (W := W) (ρ := ρ)) :=
  continuous_quot_lift _ (continuous_quot_mk.comp OnePoint.continuous_coe)

/-- The class map `ξ(V, W) → ξ(V, W)/G` tends coclosed-compact to coclosed-compact:
a closed compact set of classes lies under a part `‖w‖ ≤ C`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem tendsto_complementOrbit_mk :
    Tendsto (Quot.mk (complementOrbitRel W ρ)) (coclosedCompact _) (coclosedCompact _) := by
  refine (hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact).2 fun K hK => ?_
  obtain ⟨C, hC⟩ := hK.2.exists_bound_of_continuousOn
    (ComplementOrbit.continuous_normVec (W := W) (ρ := ρ)).continuousOn
  refine ⟨{p | ‖p.1.2‖ ≤ C}, (isClosed_isCompact_bundle V W C), fun p hp hpK => hp ?_⟩
  exact (Real.le_norm_self _).trans (hC _ hpK)

/-- `O(V, W)/G → Th(ξ(V, W)/G)` is continuous.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem continuous_toComplementOrbitThom :
    Continuous (toComplementOrbitThom (W := W) (ρ := ρ)) :=
  continuous_quot_lift _ (OnePoint.continuous_map continuous_quot_mk tendsto_complementOrbit_mk)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- `Th(ξ(V, W)/G) → O(V, W)/G` is continuous; at `∞`: an open `U ∋ [∞]` pulls back to
an open set of `O(V, W)` whose complement in `ξ(V, W)` is compact and `G`-stable, and its image
is a closed compact set of classes off which the map lands in `U`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem continuous_ofComplementOrbitThom :
    Continuous (ofComplementOrbitThom (W := W) (ρ := ρ)) := by
  rw [continuous_iff_continuousAt]
  intro z
  induction z using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty]
    intro s hs
    obtain ⟨U, hUs, hU, hbU⟩ := mem_nhds_iff.1 hs
    have hO : IsOpen (Quot.mk (orbitRel W ρ) ⁻¹' U) := hU.preimage continuous_quot_mk
    have hinf : (∞ : OrthogonalEmbeddingSpace V W) ∈ Quot.mk (orbitRel W ρ) ⁻¹' U := hbU
    obtain ⟨-, hCk⟩ := (OnePoint.isOpen_iff_of_mem hinf).1 hO
    have hcl : IsClosed (ComplementOrbit.toLevel (W := W) (ρ := ρ) ⁻¹' Uᶜ) :=
      hU.isClosed_compl.preimage ComplementOrbit.continuous_toLevel
    refine ⟨_, hcl, (hCk.image continuous_quot_mk).of_isClosed_subset hcl ?_, ?_⟩
    · rintro ⟨c⟩ hc
      exact ⟨c, hc, rfl⟩
    · intro c hc
      exact hUs (not_not.1 hc)
  | coe c =>
    rw [OnePoint.continuousAt_coe]
    exact ComplementOrbit.continuous_toLevel.continuousAt

variable (W ρ) in
/-- `O(V, W)/G ≅ Th(ξ(V, W)/G)`, `[φ, w] ↦ [φ, w]`, `[∞] ↦ ∞`, for every group `G`
acting through `ρ`: the orbit space of the Thom space of `ξ(V, W)` is the Thom space of the
orbit bundle over `L(V, W)/G`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def semifreeLevelThomHomeomorph : SemifreeLevel W ρ ≃ₜ ComplementOrbitThom W ρ where
  toFun := toComplementOrbitThom
  invFun := ofComplementOrbitThom
  left_inv x := by
    obtain ⟨y⟩ := x
    induction y using OnePoint.rec <;> rfl
  right_inv z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe c =>
      obtain ⟨p⟩ := c
      rfl
  continuous_toFun := continuous_toComplementOrbitThom
  continuous_invFun := continuous_ofComplementOrbitThom

/-- The action of `O` on the Thom spaces `Th(ξ(V, −)/G)`:
`([φ, w], (ψ, u)) ↦ [ψ ∘ φ, ψ w + u]`; `∞` and the point `∞` of `O(W, W')` give `∞`.
The composition is the existing `comp`, not declared again.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def ComplementOrbitThom.act (z : ComplementOrbitThom W ρ) (f : OrthogonalEmbeddingSpace W W') :
    ComplementOrbitThom W' ρ :=
  z.elim ∞ (Quot.lift
    (fun p => OnePoint.map (Quot.mk _) (comp (p : OrthogonalEmbeddingSpace V W) f))
    fun p _ ⟨g, hg⟩ => by
      rw [hg, precomp_comp]
      exact (map_mk_precomp g _).symm)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
/-- `O(V, W)/G ≅ Th(ξ(V, W)/G)` carries the action of `O` on `O(V, −)/G` to the action
`([φ, w], (ψ, u)) ↦ [ψ ∘ φ, ψ w + u]` on the Thom spaces.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem toComplementOrbitThom_act (x : SemifreeLevel W ρ) (f : OrthogonalEmbeddingSpace W W') :
    toComplementOrbitThom (x.act f) = (toComplementOrbitThom x).act f := by
  obtain ⟨y⟩ := x
  induction y using OnePoint.rec with
  | infty => induction f using OnePoint.rec <;> rfl
  | coe p => rfl

end Level

section Spectrum

variable {G : Type*} [Group G]

/-- The semifree orthogonal spectrum `F_{G,V} = F_{G,V} S⁰` as a global Thom spectrum, level by
level: its value `(F_{G,V})(W) = O(V, W)/G` is homeomorphic to the Thom space of the
complement bundle over `L(V, W)/G` (total space `ξ(V, W)/G`, fibre `W − φ(V)` over `[φ]`), by
`[φ, w] ↦ [φ, w]`. At `G = O(m)`, `V = ν_m`, `W = ℝ^{m+n}` this is the source's
`F_{O(m),ν_m}(ℝ^{m+n}) = O(ℝᵐ, ℝ^{m+n})/O(m) = Th` over `Gr_m(ℝ^{m+n})`, the `(m + n)`th space
of `MTO(m)`. This declaration does not construct `MTO(m)`, `MTSO(m)`, or the comparison with
`OrthogonalSpectrum.semifreeSpectrum`.
Here `G` is any group and `ρ` any homomorphism (the source takes `G` compact Lie and `V` a
representation). The source states only the case `O(m)`; the level form for general `G` is
not stated there.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def semifreeThomLevel {V : LinearIsometryEquivCat.{u}} (ρ : G →* (V.carrier ≃ₗᵢ[ℝ] V.carrier))
    (W : LinearIsometryEquivCat.{u}) :
    (semifreeLevelSpectrum ρ).X W ≃ₜ ComplementOrbitThom W.carrier ρ :=
  semifreeLevelThomHomeomorph W.carrier ρ

/-- The level homeomorphisms of `F_{G,V}` with the Thom spaces over `L(V, −)/G` commute with the
structure of `F_{G,V}`: a point `(ψ, u)` of `O(W, W')` acts on the Thom side by
`[φ, w] ↦ [ψ ∘ φ, ψ w + u]`, the structure maps of the Thom spaces of the complement bundles.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem semifreeThomLevel_act {V : LinearIsometryEquivCat.{u}}
    (ρ : G →* (V.carrier ≃ₗᵢ[ℝ] V.carrier)) {W W' : LinearIsometryEquivCat.{u}}
    (x : (semifreeLevelSpectrum ρ).X W) (f : OrthogonalEmbeddingSpace W.carrier W'.carrier) :
    semifreeThomLevel ρ W' ((semifreeLevelSpectrum ρ).act W W' x f) =
      (semifreeThomLevel ρ W x).act f :=
  toComplementOrbitThom_act (W := W.carrier) x f

end Spectrum

section Grassmann

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- At `G = O(V)` the Thom space over `L(V, W)/O(V)` is homeomorphic to the Thom space
of the complement of the tautological bundle over `Gr_m(W)`, `m = dim V`, via
`[φ, w] ↦ (φ(V), w)`. This is the source's `L(ℝᵐ, ℝ^{m+n})/O(m) = Gr_m(ℝ^{m+n})`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def complementOrbitGrassmannHomeomorph :
    ComplementOrbitThom W (MonoidHom.id (V ≃ₗᵢ[ℝ] V)) ≃ₜ
      GrassmannComplementThom W (Module.finrank ℝ V) :=
  (semifreeLevelThomHomeomorph W (MonoidHom.id (V ≃ₗᵢ[ℝ] V))).symm.trans
    toGrassmannComplementHomeomorph

end Grassmann

end OrthogonalEmbeddingSpace

import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeThom

noncomputable section

namespace SemifreeThomSanity

open OrthogonalEmbeddingSpace
open scoped OnePoint

local notation "idB" => (Subtype.mk (ContinuousLinearMap.id ℝ ℝ, (0 : ℝ))
  (And.intro (fun _ => rfl) (fun _ => inner_zero_right _)) : OrthogonalComplementBundle ℝ ℝ)
local notation "negB" => (Subtype.mk (-ContinuousLinearMap.id ℝ ℝ, (0 : ℝ))
  (And.intro (fun v => norm_neg v) (fun _ => inner_zero_right _)) : OrthogonalComplementBundle ℝ ℝ)
local notation "Oone" => MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ)
local notation "Etriv" => (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))

/-- `precomp`, `complementOrbitRel`, computed: `(Id, 0) · (−1) = (−Id, 0)`, so the two points of
`ξ(ℝ, ℝ)` are related over `O(1)`; over the trivial group they are not.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem complementOrbitRel_values :
    complementOrbitRel ℝ Oone idB negB ∧ ¬ complementOrbitRel ℝ Etriv idB negB := by
  have hneg : precomp (LinearIsometryEquiv.neg ℝ) (idB : OrthogonalEmbeddingSpace ℝ ℝ) = negB :=
    congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl) rfl))
  refine ⟨⟨LinearIsometryEquiv.neg ℝ, hneg.symm⟩, ?_⟩
  rintro ⟨g, hg⟩
  have h1 : (negB : OrthogonalEmbeddingSpace ℝ ℝ) = idB := hg.trans
    (congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl) rfl)))
  have h2 := congrArg (fun q : OrthogonalComplementBundle ℝ ℝ => q.1.1 1)
    (OnePoint.coe_injective h1)
  change -(1 : ℝ) = 1 at h2
  norm_num at h2

/-- Over the trivial group `φ(1)` is an invariant of the classes of `ξ(ℝ, ℝ)`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem trivial_rel_apply_one (p q : OrthogonalComplementBundle ℝ ℝ)
    (h : complementOrbitRel ℝ Etriv p q) : p.1.1 1 = q.1.1 1 := by
  obtain ⟨g, hg⟩ := h
  have h1 : (q : OrthogonalEmbeddingSpace ℝ ℝ) = p := hg.trans
    (congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl) rfl)))
  rw [OnePoint.coe_injective h1]

/-- `ComplementOrbit`, computed: in `ξ(ℝ, ℝ)/O(1)` the classes of `(Id, 0)` and `(−Id, 0)` agree
(`L(ℝ, ℝ)/O(1) = Gr₁(ℝ)` is one point); in `ξ(ℝ, ℝ)/e` they differ.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem complementOrbit_values :
    (Quot.mk _ idB : ComplementOrbit ℝ Oone) = Quot.mk _ negB ∧
      (Quot.mk _ idB : ComplementOrbit ℝ Etriv) ≠ Quot.mk _ negB := by
  refine ⟨Quot.sound complementOrbitRel_values.1, fun h => ?_⟩
  have h2 := congrArg (Quot.lift (fun p : OrthogonalComplementBundle ℝ ℝ => p.1.1 1)
    trivial_rel_apply_one) h
  change (1 : ℝ) = -1 at h2
  norm_num at h2

/-- `ComplementOrbitThom`, computed: in `Th(ξ(ℝ, ℝ)/e)` the points `[Id, 0]`, `[−Id, 0]` and `∞`
are distinct; in `Th(ξ(ℝ, ℝ)/O(1))` the first two are one point, not `∞`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem complementOrbitThom_values :
    ((Quot.mk _ idB : ComplementOrbit ℝ Etriv) : ComplementOrbitThom ℝ Etriv) ≠
        (Quot.mk _ negB : ComplementOrbit ℝ Etriv) ∧
      ((Quot.mk _ idB : ComplementOrbit ℝ Etriv) : ComplementOrbitThom ℝ Etriv) ≠ ∞ ∧
      ((Quot.mk _ idB : ComplementOrbit ℝ Oone) : ComplementOrbitThom ℝ Oone) =
        (Quot.mk _ negB : ComplementOrbit ℝ Oone) :=
  ⟨fun h => complementOrbit_values.2 (OnePoint.coe_injective h), OnePoint.coe_ne_infty _,
    congrArg OnePoint.some complementOrbit_values.1⟩

/-- `ComplementOrbit.normVec`, computed: at `V = 0`, `W = ℝ` (where `O(0, ℝ)` is the circle
`ℝ ∪ {∞}`), the class of `(0, 3)` has vector of length `3`, not `0`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem normVec_value :
    ComplementOrbit.normVec (Quot.mk (complementOrbitRel ℝ (1 : Unit →* (PUnit ≃ₗᵢ[ℝ] PUnit)))
      (⟨(0, 3), fun v => by simp, fun _ => inner_zero_left _⟩ :
        OrthogonalComplementBundle PUnit ℝ)) = 3 := by
  change ‖(3 : ℝ)‖ = 3
  norm_num

/-- `toComplementOrbitThom`, computed: over the trivial group it separates `[(Id, 0)]` and
`[(−Id, 0)]` of `O(ℝ, ℝ)/e`, and it sends neither to `∞`; the base point goes to `∞`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem toComplementOrbitThom_values :
    toComplementOrbitThom (Quot.mk _ (idB : OrthogonalEmbeddingSpace ℝ ℝ) : SemifreeLevel ℝ Etriv)
        ≠ toComplementOrbitThom (Quot.mk _ (negB : OrthogonalEmbeddingSpace ℝ ℝ)) ∧
      toComplementOrbitThom (Quot.mk _ (idB : OrthogonalEmbeddingSpace ℝ ℝ) : SemifreeLevel ℝ Etriv)
        ≠ ∞ ∧
      toComplementOrbitThom (SemifreeLevel.base ℝ Etriv) = ∞ :=
  ⟨complementOrbitThom_values.1, complementOrbitThom_values.2.1, rfl⟩

/-- `ComplementOrbit.toLevel`, `ofComplementOrbitThom`, computed: `[Id, 0] ∈ Th(ξ(ℝ, ℝ)/O(1))`
goes to a point of `O(ℝ, ℝ)/O(1)` other than the base point, `∞` to the base point; over the
trivial group `[Id, 0]` and `[−Id, 0]` go to distinct points.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem ofComplementOrbitThom_values :
    ofComplementOrbitThom (((Quot.mk _ idB : ComplementOrbit ℝ Oone)) : ComplementOrbitThom ℝ Oone)
        ≠ SemifreeLevel.base ℝ Oone ∧
      ofComplementOrbitThom (∞ : ComplementOrbitThom ℝ Oone) = SemifreeLevel.base ℝ Oone ∧
      ComplementOrbit.toLevel (Quot.mk _ idB : ComplementOrbit ℝ Etriv) ≠
        ComplementOrbit.toLevel (Quot.mk _ negB) := by
  refine ⟨fun h => ?_, rfl, fun h => ?_⟩
  · have key : ∀ a b : OrthogonalEmbeddingSpace ℝ ℝ, orbitRel ℝ Oone a b →
        (a = ∞) = (b = ∞) := by
      rintro a b ⟨g, rfl⟩
      induction a using OnePoint.rec with
      | infty => rfl
      | coe p => exact propext ⟨fun h => absurd h (OnePoint.coe_ne_infty _),
          fun h => absurd h (OnePoint.coe_ne_infty _)⟩
    have h2 := congrArg (Quot.lift (fun y => y = ∞) key) h
    exact OnePoint.coe_ne_infty _ (cast h2.symm rfl)
  · have h' : (semifreeLevelThomHomeomorph ℝ Etriv).symm
        ((Quot.mk _ idB : ComplementOrbit ℝ Etriv) : ComplementOrbitThom ℝ Etriv) =
        (semifreeLevelThomHomeomorph ℝ Etriv).symm
          ((Quot.mk _ negB : ComplementOrbit ℝ Etriv) : ComplementOrbitThom ℝ Etriv) := h
    exact complementOrbitThom_values.1 ((semifreeLevelThomHomeomorph ℝ Etriv).symm.injective h')

/-- `semifreeLevelThomHomeomorph`, computed: over `O(1)` it sends `[(−Id, 0)]` and `[(Id, 0)]` of
`O(ℝ, ℝ)/O(1)` to the same point `[Id, 0]` of the Thom space; over the trivial group the images
differ; its inverse sends `∞` to the base point.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem semifreeLevelThomHomeomorph_values :
    semifreeLevelThomHomeomorph ℝ Oone (Quot.mk _ (negB : OrthogonalEmbeddingSpace ℝ ℝ)) =
        semifreeLevelThomHomeomorph ℝ Oone (Quot.mk _ (idB : OrthogonalEmbeddingSpace ℝ ℝ)) ∧
      semifreeLevelThomHomeomorph ℝ Etriv (Quot.mk _ (negB : OrthogonalEmbeddingSpace ℝ ℝ)) ≠
        semifreeLevelThomHomeomorph ℝ Etriv (Quot.mk _ (idB : OrthogonalEmbeddingSpace ℝ ℝ)) ∧
      (semifreeLevelThomHomeomorph ℝ Oone).symm ∞ = SemifreeLevel.base ℝ Oone :=
  ⟨complementOrbitThom_values.2.2.symm, fun h => complementOrbitThom_values.1 h.symm, rfl⟩

/-- `ComplementOrbitThom.act`, computed: `(−Id, 0) ∈ O(ℝ, ℝ)` moves `[Id, 0]` to `[−Id, 0]` in
`Th(ξ(ℝ, ℝ)/e)`, a point other than `[Id, 0]`; in `Th(ξ(ℝ, ℝ)/O(1))` it fixes `[Id, 0]`; the
point `∞` of `O(ℝ, ℝ)` sends everything to `∞`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem act_values :
    ComplementOrbitThom.act (((Quot.mk _ idB : ComplementOrbit ℝ Etriv)) :
        ComplementOrbitThom ℝ Etriv) (negB : OrthogonalEmbeddingSpace ℝ ℝ) =
        ((Quot.mk _ negB : ComplementOrbit ℝ Etriv) : ComplementOrbitThom ℝ Etriv) ∧
      ComplementOrbitThom.act (((Quot.mk _ idB : ComplementOrbit ℝ Etriv)) :
        ComplementOrbitThom ℝ Etriv) (negB : OrthogonalEmbeddingSpace ℝ ℝ) ≠
        ((Quot.mk _ idB : ComplementOrbit ℝ Etriv) : ComplementOrbitThom ℝ Etriv) ∧
      ComplementOrbitThom.act (((Quot.mk _ idB : ComplementOrbit ℝ Oone)) :
        ComplementOrbitThom ℝ Oone) (negB : OrthogonalEmbeddingSpace ℝ ℝ) =
        ((Quot.mk _ idB : ComplementOrbit ℝ Oone) : ComplementOrbitThom ℝ Oone) ∧
      ComplementOrbitThom.act (((Quot.mk _ idB : ComplementOrbit ℝ Oone)) :
        ComplementOrbitThom ℝ Oone) (∞ : OrthogonalEmbeddingSpace ℝ ℝ) = ∞ := by
  have hc : ∀ {G : Type} [Group G] (ρ : G →* (ℝ ≃ₗᵢ[ℝ] ℝ)),
      ComplementOrbitThom.act (((Quot.mk _ idB : ComplementOrbit ℝ ρ)) :
        ComplementOrbitThom ℝ ρ) (negB : OrthogonalEmbeddingSpace ℝ ℝ) =
        ((Quot.mk _ negB : ComplementOrbit ℝ ρ) : ComplementOrbitThom ℝ ρ) := fun _ =>
    congrArg OnePoint.some (congrArg (Quot.mk _) (Subtype.ext (Prod.ext
      (ContinuousLinearMap.ext fun _ => rfl) (by simp))))
  refine ⟨hc _, fun h => complementOrbitThom_values.1 ((hc _).symm.trans h).symm, ?_, rfl⟩
  exact (hc _).trans complementOrbitThom_values.2.2.symm

/-- The main theorem `toComplementOrbitThom_act`, applied over `O(1)` at `x = [(Id, 0)]`,
`f = (−Id, 0)`: the Thom point of `x ∘ f`, i.e. of `[(−Id, 0)]`, is `[Id, 0]` acted on by `f`,
which is `[Id, 0]` again.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem toComplementOrbitThom_act_applied :
    toComplementOrbitThom (SemifreeLevel.act (Quot.mk _ (idB : OrthogonalEmbeddingSpace ℝ ℝ) :
        SemifreeLevel ℝ Oone) (negB : OrthogonalEmbeddingSpace ℝ ℝ)) =
      ((Quot.mk _ idB : ComplementOrbit ℝ Oone) : ComplementOrbitThom ℝ Oone) := by
  rw [toComplementOrbitThom_act]
  exact act_values.2.2.1

/-- `semifreeThomLevel`, at the print's `G = O(1)`, `V = ν₁`, level `ℝ`: the generator
`[Id]` of `F_{O(1),ν₁}` and the class of `(−Id, 0)` have the same Thom point `[Id, 0]`, not `∞`
(`L(ℝ, ℝ)/O(1) = Gr₁(ℝ)` is one point); over the trivial group the two Thom points differ.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem semifreeThomLevel_values :
    semifreeThomLevel (V := ⟨ℝ⟩) Oone ⟨ℝ⟩ (SemifreeLevel.unit Oone) =
        semifreeThomLevel (V := ⟨ℝ⟩) Oone ⟨ℝ⟩ (Quot.mk _ (negB : OrthogonalEmbeddingSpace ℝ ℝ)) ∧
      semifreeThomLevel (V := ⟨ℝ⟩) Oone ⟨ℝ⟩ (SemifreeLevel.unit Oone) ≠ ∞ ∧
      semifreeThomLevel (V := ⟨ℝ⟩) Etriv ⟨ℝ⟩ (SemifreeLevel.unit Etriv) ≠
        semifreeThomLevel (V := ⟨ℝ⟩) Etriv ⟨ℝ⟩ (Quot.mk _ (negB : OrthogonalEmbeddingSpace ℝ ℝ)) :=
  ⟨complementOrbitThom_values.2.2, OnePoint.coe_ne_infty _, complementOrbitThom_values.1⟩

/-- Degenerate case: for `V = ℝ` and `W = PUnit`, the Thom space `ComplementOrbitThom PUnit ρ`
is a subsingleton. There is no isometric embedding of `ℝ` into `PUnit`, so every point of
the embedding space is the base point `∞`.
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem semifreeThomLevel_zero {G : Type} [Group G] (ρ : G →* (ℝ ≃ₗᵢ[ℝ] ℝ)) :
    Subsingleton (ComplementOrbitThom PUnit ρ) := by
  have hx : ∀ x : OrthogonalEmbeddingSpace ℝ PUnit, x = ∞ := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      have h := p.2.1 1
      simp at h
  have : Subsingleton ((semifreeLevelSpectrum (V := ⟨ℝ⟩) ρ).X ⟨PUnit⟩) := ⟨fun a b => by
    obtain ⟨x⟩ := a
    obtain ⟨y⟩ := b
    exact congrArg (Quot.mk _) ((hx x).trans (hx y).symm)⟩
  exact (semifreeThomLevel (V := ⟨ℝ⟩) ρ ⟨PUnit⟩).symm.injective.subsingleton

/-- The main theorem `semifreeThomLevel_act`, applied in `F_{e,ℝ}` at level `ℝ`: acting by
`(−Id, 0) ∈ O(ℝ, ℝ)` on the generator and passing to the Thom side gives `[Id, 0]` acted on by
`(−Id, 0)`, which is `[−Id, 0]`, not the Thom point `[Id, 0]` of the generator.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem semifreeThomLevel_act_applied :
    semifreeThomLevel (V := ⟨ℝ⟩) Etriv ⟨ℝ⟩
        ((semifreeLevelSpectrum (V := ⟨ℝ⟩) Etriv).act ⟨ℝ⟩ ⟨ℝ⟩
          (SemifreeLevel.unit Etriv) ((negB : OrthogonalEmbeddingSpace ℝ ℝ))) ≠
      semifreeThomLevel (V := ⟨ℝ⟩) Etriv ⟨ℝ⟩ (SemifreeLevel.unit Etriv) := by
  intro h
  have h2 := (semifreeThomLevel_act (V := ⟨ℝ⟩) Etriv (W := ⟨ℝ⟩) (W' := ⟨ℝ⟩)
    (SemifreeLevel.unit Etriv) (negB : OrthogonalEmbeddingSpace ℝ ℝ)).symm.trans h
  exact act_values.2.1 h2

/-- The main theorem `semifreeThomLevel_act`, applied in `F_{O(1),ν₁}` at level `ℝ`: acting by
`(−Id, 0)` on the generator and passing to the Thom side gives `[Id, 0]` acted on by `(−Id, 0)`,
which over `O(1)` is `[Id, 0]` again, the Thom point of the generator.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem semifreeThomLevel_act_applied_orthogonal :
    semifreeThomLevel (V := ⟨ℝ⟩) Oone ⟨ℝ⟩
        ((semifreeLevelSpectrum (V := ⟨ℝ⟩) Oone).act ⟨ℝ⟩ ⟨ℝ⟩
          (SemifreeLevel.unit Oone) ((negB : OrthogonalEmbeddingSpace ℝ ℝ))) =
      semifreeThomLevel (V := ⟨ℝ⟩) Oone ⟨ℝ⟩ (SemifreeLevel.unit Oone) :=
  (semifreeThomLevel_act (V := ⟨ℝ⟩) Oone (W := ⟨ℝ⟩) (W' := ⟨ℝ⟩)
    (SemifreeLevel.unit Oone) (negB : OrthogonalEmbeddingSpace ℝ ℝ)).trans act_values.2.2.1

/-- `complementOrbitGrassmannHomeomorph`, computed: at `G = O(1)`, `V = W = ℝ` the Thom point
`[−Id, 0]` goes to `(φ(ℝ), 0)` with `φ(ℝ) = ℝ` the whole line (the image of `φ = −Id`, not its
kernel) and vector `0`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem complementOrbitGrassmannHomeomorph_value :
    complementOrbitGrassmannHomeomorph (V := ℝ) (W := ℝ)
        ((Quot.mk _ negB : ComplementOrbit ℝ Oone) : ComplementOrbitThom ℝ Oone) =
      OnePoint.some (imagePoint negB) ∧ (imagePoint negB).1.1.1 = ⊤ ∧
      (imagePoint negB).1.2 = 0 := by
  refine ⟨rfl, ?_, rfl⟩
  change LinearMap.range ((-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = ⊤
  exact LinearMap.range_eq_top.2 fun y => ⟨-y, by simp⟩

/-- The main theorems `continuous_toComplementOrbitThom`, `continuous_ofComplementOrbitThom` and
`tendsto_complementOrbit_mk`, applied at `V = ℝ`, `W = ℝ²`, `G = O(1)` (`ξ(ℝ, ℝ²)` is not
compact; `O(1)` acts freely by the sign).
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem topology_applied :
    Continuous (toComplementOrbitThom (V := ℝ) (W := EuclideanSpace ℝ (Fin 2)) (ρ := Oone)) ∧
      Continuous (ofComplementOrbitThom (V := ℝ) (W := EuclideanSpace ℝ (Fin 2)) (ρ := Oone)) ∧
      Filter.Tendsto (Quot.mk (complementOrbitRel (EuclideanSpace ℝ (Fin 2)) Oone))
        (Filter.coclosedCompact _) (Filter.coclosedCompact _) :=
  ⟨continuous_toComplementOrbitThom, continuous_ofComplementOrbitThom, tendsto_complementOrbit_mk⟩

end SemifreeThomSanity

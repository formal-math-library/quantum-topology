import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeLevel

noncomputable section

namespace SemifreeLevelSanity

open OrthogonalEmbeddingSpace Module
open scoped OnePoint InnerProductSpace

/-- The point `(Id_ℝ, 0)` of `ξ(ℝ, ℝ)`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def idBundle : OrthogonalComplementBundle ℝ ℝ :=
  ⟨(ContinuousLinearMap.id ℝ ℝ, 0), fun _ => rfl, fun _ => inner_zero_right _⟩

/-- The point `(Id_ℝ, 0)` of `O(ℝ, ℝ)`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def idPt : OrthogonalEmbeddingSpace ℝ ℝ := OnePoint.some idBundle

/-- The point `(−Id_ℝ, 0) = (Id_ℝ, 0) · (−1)` of `O(ℝ, ℝ)`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def negPt : OrthogonalEmbeddingSpace ℝ ℝ := precomp (LinearIsometryEquiv.neg ℝ) idPt

/-- If `dim W < dim V`, then the level `SemifreeLevel W ρ` has at most one point.
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem semifreeLevel_subsingleton {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {G : Type} [Group G] (ρ : G →* (V ≃ₗᵢ[ℝ] V))
    (h : finrank ℝ W < finrank ℝ V) : Subsingleton (SemifreeLevel W ρ) := by
  have hξ : IsEmpty (OrthogonalComplementBundle V W) := ⟨fun p =>
    absurd (LinearMap.finrank_le_finrank_of_injective (injective_of_mem p)) (not_le.2 h)⟩
  have hx : ∀ x : OrthogonalEmbeddingSpace V W, x = ∞ := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p => exact (IsEmpty.false p).elim
  refine ⟨fun a b => ?_⟩
  obtain ⟨x⟩ := a
  obtain ⟨y⟩ := b
  exact congrArg (Quot.mk _) ((hx x).trans (hx y).symm)

/-- For `V = ℝᵐ` and `W = ℝ^{m+n}`, the map `toGrassmannComplement` is a bijection. It identifies
the level `O(ℝᵐ, ℝ^{m+n})/O(m)` with the `(m + n)`th space of `MTO(m)` as sets. This is a
special case of `toGrassmannComplement_bijective`.
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem mto_level_bijective (m n : ℕ) :
    Function.Bijective (toGrassmannComplement (V := EuclideanSpace ℝ (Fin m))
      (W := EuclideanSpace ℝ (Fin (m + n)))) :=
  toGrassmannComplement_bijective

/-- `precomp`, computed: `(Id, 0) · (−1) = (−Id, 0)` is not `(Id, 0)` in `O(ℝ, ℝ)` (a reading
that forgets the action, or acts on the vector `w` alone, fails it).
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem negPt_ne_idPt : negPt ≠ idPt := fun h => by
  have h1 := congrArg (fun q : OrthogonalComplementBundle ℝ ℝ => q.1.1 1) (OnePoint.coe_injective h)
  change -(1 : ℝ) = 1 at h1
  norm_num at h1

/-- `orbitRel`, `SemifreeLevel`, computed: in `O(ℝ, ℝ)/O(1)` the classes of `(−Id, 0)` and
`(Id, 0)` agree, in `O(ℝ, ℝ)/e` (trivial group) they differ. A reading that forgets the quotient
fails the first; one that divides by all of `O(V)` whatever `G` is fails the second.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem semifreeLevel_quotient_depends_on_G :
    (Quot.mk _ negPt : SemifreeLevel ℝ (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ))) = Quot.mk _ idPt ∧
      (Quot.mk _ negPt : SemifreeLevel ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) ≠ Quot.mk _ idPt := by
  refine ⟨(Quot.sound ⟨LinearIsometryEquiv.neg ℝ, rfl⟩).symm, fun h => negPt_ne_idPt ?_⟩
  have hone : ∀ x : OrthogonalEmbeddingSpace ℝ ℝ, precomp 1 x = x := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p => exact congrArg OnePoint.some (Subtype.ext (Prod.ext
        (ContinuousLinearMap.ext fun _ => rfl) rfl))
  exact congrArg (Quot.lift (r := orbitRel ℝ (1 : Unit →* (ℝ ≃ₗᵢ[ℝ] ℝ))) _root_.id
    (fun x _ ⟨g, hg⟩ => hg ▸ (hone x).symm)) h

/-- `imagePoint`, computed: `(Id_ℝ, 0) ↦ (ℝ, 0)`, the image plane is all of `ℝ` (not the kernel
`0`) and the vector is `0`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem imagePoint_idBundle :
    (imagePoint idBundle).1.1.1 = ⊤ ∧ (imagePoint idBundle).1.2 = 0 :=
  ⟨LinearMap.range_id, rfl⟩

/-- `GrassmannComplement`, computed: over `Gr₁(ℝ) = {ℝ}` the complement of `γ₁` is `ℝᗮ = 0`,
so the total space is one point, `(ℝ, 0)`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem grassmannComplement_eq (z : GrassmannComplement ℝ (finrank ℝ ℝ)) :
    z = imagePoint idBundle := by
  obtain ⟨⟨P, w⟩, hw⟩ := z
  have hP : P.1 = ⊤ := Submodule.eq_top_of_finrank_eq (Module.finrank_eq_of_rank_eq P.2)
  have hw0 : w = 0 := by
    have hw' : w ∈ (⊤ : Submodule ℝ ℝ)ᗮ := hP ▸ hw
    rw [Submodule.top_orthogonal_eq_bot] at hw'
    exact (Submodule.mem_bot ℝ).1 hw'
  exact Subtype.ext (Prod.ext (Subtype.ext (hP.trans imagePoint_idBundle.1.symm))
    (hw0.trans imagePoint_idBundle.2.symm))

/-- `GrassmannComplementThom`, computed: the Thom space of `γ₁(ℝ)^⊥` has exactly two points,
`(ℝ, 0)` and `∞` (a reading with the tautological bundle in place of its complement would give
`Th(γ₁(ℝ)) = S¹`, uncountable).
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem card_grassmannComplementThom :
    Nat.card (GrassmannComplementThom ℝ (finrank ℝ ℝ)) = 2 := by
  let hu : Unique (GrassmannComplement ℝ (finrank ℝ ℝ)) :=
    ⟨⟨imagePoint idBundle⟩, grassmannComplement_eq⟩
  change Nat.card (Option (GrassmannComplement ℝ (finrank ℝ ℝ))) = 2
  rw [Finite.card_option, Nat.card_unique]

/-- `SemifreeLevel`, `toGrassmannComplement`, computed: `F_{O(1),ν₁}(ℝ) = O(ℝ, ℝ)/O(1)` has
exactly two points (`O(ℝ, ℝ)` itself has three: `(±Id, 0)` and `∞`).
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem card_semifreeLevel_orthogonal_one :
    Nat.card (SemifreeLevel ℝ (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ))) = 2 :=
  (Nat.card_eq_of_bijective _ toGrassmannComplement_bijective).trans
    card_grassmannComplementThom

/-- `SemifreeLevel.base`, `toGrassmannComplement`, computed: in `O(ℝ, ℝ)/O(1)` the class of
`(Id, 0)` is not the base point; `toGrassmannComplement` sends it to `(ℝ, 0)` and the base point
to `∞`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem idPt_ne_base :
    toGrassmannComplement (Quot.mk _ idPt) = OnePoint.some (imagePoint idBundle) ∧
      toGrassmannComplement (SemifreeLevel.base ℝ (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ))) = ∞ ∧
      (Quot.mk _ idPt : SemifreeLevel ℝ (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ))) ≠
        SemifreeLevel.base ℝ (MonoidHom.id (ℝ ≃ₗᵢ[ℝ] ℝ)) :=
  ⟨rfl, rfl, fun h => OnePoint.coe_ne_infty (imagePoint idBundle)
    (congrArg toGrassmannComplement h)⟩

end SemifreeLevelSanity

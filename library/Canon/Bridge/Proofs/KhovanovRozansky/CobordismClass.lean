import Canon.Bridge.Proofs.KhovanovRozansky.GradedHom
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Functoriality.Proofs
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Isotopy

/-!
# The class of the map of a cobordism

Between diagrams drawn on its two ends a cobordism has one map in homology up to non-zero factors,
hence one morphism of bigraded spaces up to units.  It depends on the cobordism only up to isotopy
relative to the boundary, is the identity for a cylinder and turns composites into composites.

## Main results

* `Canon.LinkHomology.KhovanovRozansky.cobordismClass`: the morphism of a cobordism.
* `cobordismClass_eq_of_sweptOut`: its value on the cobordism of one step.
* `cobordismClass_congr`, `cobordismClass_cylinder`, `cobordismClass_composite`: its laws.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

variable {n : ℕ} {L₀ L₁ L₂ : Link} {D₀ D₁ D₂ : LinkDiagram}

/-- A map of a cobordism is one of every isotopic cobordism. -/
theorem IsCobordismMap.of_isotopic {S T : LinkCobordism L₀ L₁} {V₀ : D₀.Drawing L₀}
    {V₁ : D₁.Drawing L₁} {φ : GradedMap n D₀ D₁} (hφ : IsCobordismMap n S V₀ V₁ φ)
    (h : S.IsIsotopicRelBoundary T) : IsCobordismMap n T V₀ V₁ φ := by
  obtain ⟨J, e₀, e₁, h₀, h₁, hmaps⟩ := hφ
  exact ⟨⟨J.sweptSurface, h.symm.trans J.isotopic, J.first, J.last, J.firstDrawing, J.lastDrawing,
    J.movie⟩, e₀, e₁, h₀, h₁, hmaps⟩

variable (hn : 0 < n)

include hn in
/-- Every cobordism has a map between given drawings. -/
theorem exists_isCobordismMap (S : LinkCobordism L₀ L₁) (V₀ : D₀.Drawing L₀)
    (V₁ : D₁.Drawing L₁) : ∃ φ, IsCobordismMap n S V₀ V₁ φ :=
  (((khovanovRozanskyHomology_functorial_proved n hn).2.2.1 L₀ L₁ S).2 D₀ D₁ V₀ V₁).1

/-- The morphism of bigraded spaces up to units of a cobordism, between diagrams drawn on its two
ends. -/
def cobordismClass (S : LinkCobordism L₀ L₁) (V₀ : D₀.Drawing L₀) (V₁ : D₁.Drawing L₁) :
    homologyObj n D₀ ⟶ homologyObj n D₁ :=
  (exists_isCobordismMap hn S V₀ V₁).choose.toProjHom

/-- The morphism of a cobordism is the class of each of its maps. -/
theorem cobordismClass_eq {S : LinkCobordism L₀ L₁} {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁}
    {φ : GradedMap n D₀ D₁} (hφ : IsCobordismMap n S V₀ V₁ φ) :
    cobordismClass hn S V₀ V₁ = φ.toProjHom :=
  GradedMap.toProjHom_eq_of_exists_smul
    (((((khovanovRozanskyHomology_functorial_proved n hn).2.2.1 L₀ L₁ S).2 D₀ D₁ V₀ V₁).2 _
      (exists_isCobordismMap hn S V₀ V₁).choose_spec).2 φ hφ)

/-- The morphism of a cobordism has the bidegree `(0, (1 - n) χ)`. -/
theorem hasDegree_cobordismClass (S : LinkCobordism L₀ L₁) (V₀ : D₀.Drawing L₀)
    (V₁ : D₁.Drawing L₁) :
    GradedModule.ProjCat.HasDegree (cobordismClass hn S V₀ V₁)
      (0, (1 - (n : ℤ)) * eulerCharacteristic S.carrier) := by
  obtain ⟨φ, hφ⟩ := exists_isCobordismMap hn S V₀ V₁
  rw [cobordismClass_eq hn hφ, ← ((((khovanovRozanskyHomology_functorial_proved n hn).2.2.1 L₀ L₁
    S).2 D₀ D₁ V₀ V₁).2 φ hφ).1]
  exact φ.hasDegree_toProjHom

/-- Isotopic cobordisms have one morphism. -/
theorem cobordismClass_congr {S T : LinkCobordism L₀ L₁} (h : S.IsIsotopicRelBoundary T)
    (V₀ : D₀.Drawing L₀) (V₁ : D₁.Drawing L₁) :
    cobordismClass hn S V₀ V₁ = cobordismClass hn T V₀ V₁ := by
  obtain ⟨φ, hφ⟩ := exists_isCobordismMap hn S V₀ V₁
  rw [cobordismClass_eq hn hφ, cobordismClass_eq hn (hφ.of_isotopic h)]

/-- When an isotopic cobordism is swept out by one step between the two drawings, the morphism of
the cobordism is the class of the map of the step. -/
theorem cobordismClass_eq_of_sweptOut {S T : LinkCobordism L₀ L₁}
    (hST : S.IsIsotopicRelBoundary T) {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁}
    {step : MovieStep D₀ D₁} (hstep : step.IsSweptOut T 0 1 V₀ V₁) {χ : GradedMap n D₀ D₁}
    (hχ : IsStepMap n step χ) : cobordismClass hn S V₀ V₁ = χ.toProjHom := by
  let I₀ : D₀.Relabelling D₀ := ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
  let I₁ : D₁.Relabelling D₁ := ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
  obtain ⟨ρ₀, hρ₀, -⟩ := exists_isStepMap_relabel n I₀
  obtain ⟨ρ₁, hρ₁, -⟩ := exists_isStepMap_relabel n I₁
  obtain ⟨a, ha, rfl⟩ := hρ₀.exists_eq_smul_id rfl rfl
  obtain ⟨b, hb, rfl⟩ := hρ₁.exists_eq_smul_id rfl rfl
  let J : Movie T 0 V₀ 1 V₁ := (Movie.nil V₀).cons step zero_lt_one T.slice_one hstep
  have hJ : IsMovieMap n J (GradedMap.comp (GradedMap.id n D₀) χ) := by
    unfold IsMovieMap
    refine ⟨_, _, ?_, hχ, rfl⟩
    unfold IsMovieMap
    rfl
  rw [cobordismClass_eq hn ⟨⟨T, hST, D₀, D₁, V₀, V₁, J⟩, I₀, I₁, ⟨fun _ _ => rfl, fun _ => rfl⟩,
    ⟨fun _ _ => rfl, fun _ => rfl⟩, _, _, _, hJ, hρ₀, hρ₁, rfl⟩]
  simp only [GradedMap.toProjHom_comp, GradedMap.toProjHom_smul ha, GradedMap.toProjHom_smul hb,
    GradedMap.toProjHom_id, Category.id_comp, Category.comp_id]

/-- When an isotopic cobordism is swept out by a movie between diagrams matched with the drawings
on the ends, the morphism of the cobordism is the class of the map of the movie between those of
the relabellings. -/
theorem cobordismClass_eq_of_movie {S T : LinkCobordism L₀ L₁}
    (hST : S.IsIsotopicRelBoundary T) {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁}
    {E₀ E₁ : LinkDiagram} {W₀ : E₀.Drawing L₀} {W₁ : E₁.Drawing L₁} (J : Movie T 0 W₀ 1 W₁)
    {e₀ : D₀.Relabelling E₀} {e₁ : E₁.Relabelling D₁}
    (h₀ : V₀.IsMatched W₀ e₀.crossing e₀.circle) (h₁ : W₁.IsMatched V₁ e₁.crossing e₁.circle)
    {ψ : GradedMap n E₀ E₁} (hψ : IsMovieMap n J ψ) {ρ₀ : GradedMap n D₀ E₀}
    (hρ₀ : IsStepMap n (.relabel e₀) ρ₀) {ρ₁ : GradedMap n E₁ D₁}
    (hρ₁ : IsStepMap n (.relabel e₁) ρ₁) :
    cobordismClass hn S V₀ V₁ = ρ₀.toProjHom ≫ ψ.toProjHom ≫ ρ₁.toProjHom := by
  rw [cobordismClass_eq hn ⟨⟨T, hST, E₀, E₁, W₀, W₁, J⟩, e₀, e₁, h₀, h₁, _, _, _, hψ, hρ₀, hρ₁,
    rfl⟩]
  simp only [GradedMap.toProjHom_comp, Category.assoc]

/-- When an isotopic cobordism is swept out by one step between diagrams matched with the drawings
on the ends, the morphism of the cobordism is the class of the map of the step between those of
the relabellings. -/
theorem cobordismClass_eq_of_matched_sweptOut {S T : LinkCobordism L₀ L₁}
    (hST : S.IsIsotopicRelBoundary T) {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁}
    {E₀ E₁ : LinkDiagram} {W₀ : E₀.Drawing L₀} {W₁ : E₁.Drawing L₁}
    {e₀ : D₀.Relabelling E₀} {e₁ : E₁.Relabelling D₁}
    (h₀ : V₀.IsMatched W₀ e₀.crossing e₀.circle) (h₁ : W₁.IsMatched V₁ e₁.crossing e₁.circle)
    {step : MovieStep E₀ E₁} (hstep : step.IsSweptOut T 0 1 W₀ W₁) {χ : GradedMap n E₀ E₁}
    (hχ : IsStepMap n step χ) {ρ₀ : GradedMap n D₀ E₀} (hρ₀ : IsStepMap n (.relabel e₀) ρ₀)
    {ρ₁ : GradedMap n E₁ D₁} (hρ₁ : IsStepMap n (.relabel e₁) ρ₁) :
    cobordismClass hn S V₀ V₁ = ρ₀.toProjHom ≫ χ.toProjHom ≫ ρ₁.toProjHom := by
  have hJ : IsMovieMap n ((Movie.nil W₀).cons step zero_lt_one T.slice_one hstep)
      (GradedMap.comp (GradedMap.id n E₀) χ) := by
    unfold IsMovieMap
    refine ⟨_, _, ?_, hχ, rfl⟩
    unfold IsMovieMap
    rfl
  rw [cobordismClass_eq_of_movie hn hST _ h₀ h₁ hJ hρ₀ hρ₁, GradedMap.toProjHom_comp,
    GradedMap.toProjHom_id, Category.id_comp]

/-- When an isotopic cobordism is an isotopy of the plane that keeps every name, the morphism of
the cobordism is the identity. -/
theorem cobordismClass_eq_id_of_planar {D : LinkDiagram} {S T : LinkCobordism L₀ L₁}
    (hST : S.IsIsotopicRelBoundary T) {V₀ : D.Drawing L₀} {V₁ : D.Drawing L₁}
    {M : D.Relabelling D} (hc : M.crossing = Equiv.refl _) (hk : M.circle = Equiv.refl _)
    (hM : T.IsPlanarIsotopyPiece 0 1 V₀ V₁ M) :
    cobordismClass hn S V₀ V₁ = 𝟙 (homologyObj n D) := by
  obtain ⟨ρ, hρ, -⟩ := exists_isStepMap_relabel n M
  obtain ⟨a, ha, rfl⟩ := hρ.exists_eq_smul_id hc hk
  rw [cobordismClass_eq_of_sweptOut hn hST (step := .relabel M) hM hρ,
    GradedMap.toProjHom_smul ha, GradedMap.toProjHom_id]

/-- The morphism of a cylinder is the identity. -/
theorem cobordismClass_cylinder {L : Link} {S : LinkCobordism L L} (hS : S.IsCylinder)
    {D : LinkDiagram} (V : D.Drawing L) : cobordismClass hn S V V = 𝟙 (homologyObj n D) := by
  obtain ⟨φ, hφ⟩ := exists_isCobordismMap hn S V V
  obtain ⟨a, ha, rfl⟩ :=
    (khovanovRozanskyHomology_functorial_proved n hn).2.2.2.1 L S hS D V φ hφ
  rw [cobordismClass_eq hn hφ, GradedMap.toProjHom_smul ha, GradedMap.toProjHom_id]

/-- The morphism of a composite is the composite of the morphisms. -/
theorem cobordismClass_composite {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    {T : LinkCobordism L₀ L₂} (hT : S.IsComposite S' T) (V₀ : D₀.Drawing L₀)
    (V₁ : D₁.Drawing L₁) (V₂ : D₂.Drawing L₂) :
    cobordismClass hn T V₀ V₂ = cobordismClass hn S V₀ V₁ ≫ cobordismClass hn S' V₁ V₂ := by
  obtain ⟨φ, hφ⟩ := exists_isCobordismMap hn S V₀ V₁
  obtain ⟨φ', hφ'⟩ := exists_isCobordismMap hn S' V₁ V₂
  obtain ⟨χ, hχ⟩ := exists_isCobordismMap hn T V₀ V₂
  obtain ⟨a, ha, rfl⟩ := (khovanovRozanskyHomology_functorial_proved n hn).2.2.2.2 L₀ L₁ L₂ S S'
    T hT D₀ D₁ D₂ V₀ V₁ V₂ φ φ' χ hφ hφ' hχ
  rw [cobordismClass_eq hn hφ, cobordismClass_eq hn hφ', cobordismClass_eq hn hχ,
    GradedMap.toProjHom_smul ha, GradedMap.toProjHom_comp]

end Canon.LinkHomology.KhovanovRozansky

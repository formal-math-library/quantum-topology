/-
Isotopies in a disc on Bar-Natan's side of the comparison.
-/
import Canon.Bridge.Proofs.KhRTwo.DegreePart
import Canon.Bridge.Proofs.KhRTwo.FormalValues
import Canon.Bridge.Proofs.KhRTwo.RestingValue
import Canon.Knot.BallSurface.Proofs.StackEuler
import Canon.Lasagna.KhovanovTheory.Proofs.Split.SideTracks
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.PositiveCycle

/-!
# Values of isotopies that rest outside a disc

The value in Bar-Natan's theory of the mirror image of an isotopy and that of the isotopy backwards
are inverse on homology, as one after the other sweeps out the product.  If the isotopy rests
outside a disc, their parts that keep the degrees are an equivalence that keeps what lies outside.

## Main results

* `KhRTwo.exists_eqOnHomology_comp`: the values cancel on homology, up to one sign.
* `KhRTwo.exists_isOutsideEquiv`: isotopies that rest outside a disc.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology
open FarFloer.HaydenSundberg (eulerCharacteristic_reverse_surface)
open FoamCat (DrawnLink planeProj)
open FurtherProofs.LasagnaAlgebra (eulerCharacteristic_mirrorCobordism isotopicB_mirrorCobordism
  mirrorCobordism mirrorCobordism_cylinder mirrorCobordism_stack)
open TopologicalFour.BallSurfaces

namespace KhRTwo

/-! ### Equivalences from maps that are inverse up to sign -/

section Equiv

variable {Z W : Canon.DrawnDiagram} {S : Set (ℝ × ℝ)}
  {F G : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram}
  {F' G' : Chains ℤ W.diagram →ₗ[ℤ] Chains ℤ Z.diagram}

/-- A left inverse on homology that is a right inverse up to sign is one. -/
theorem eqOnHomology_comp_of_left
    (hF : khovanovDifferential ℤ W.diagram ∘ₗ F = F ∘ₗ khovanovDifferential ℤ Z.diagram)
    (hF' : khovanovDifferential ℤ Z.diagram ∘ₗ F' = F' ∘ₗ khovanovDifferential ℤ W.diagram)
    (h : EqOnHomology ℤ (F' ∘ₗ F) LinearMap.id) {τ : ℤˣ}
    (h' : EqOnHomology ℤ ((τ : ℤ) • (F ∘ₗ F')) LinearMap.id) :
    EqOnHomology ℤ (F ∘ₗ F') LinearMap.id := by
  have h1 : EqOnHomology ℤ ((τ : ℤ) • F) F :=
    ((h.comp_left hF).zsmul τ).symm.trans (h'.comp_right hF)
  exact (h1.comp_right hF').symm.trans h'

/-- Chain maps that keep the outside, agree on homology with their parts that keep the degrees and
are inverse there up to sign give an equivalence. -/
theorem exists_isOutsideEquiv_of_comp (hm : Matches Z W id S) (hm' : Matches W Z id S)
    (hG : khovanovDifferential ℤ W.diagram ∘ₗ G = G ∘ₗ khovanovDifferential ℤ Z.diagram)
    (hG' : khovanovDifferential ℤ Z.diagram ∘ₗ G' = G' ∘ₗ khovanovDifferential ℤ W.diagram)
    (hk : KeepsOutside Z W id S G) (hk' : KeepsOutside W Z id S G')
    (he : EqOnHomology ℤ (shiftPart (shiftBetween Z.diagram W.diagram) G) G)
    (he' : EqOnHomology ℤ (shiftPart (shiftBetween W.diagram Z.diagram) G') G')
    {σ τ : ℤˣ} (hσ : EqOnHomology ℤ ((σ : ℤ) • (G' ∘ₗ G)) LinearMap.id)
    (hτ : EqOnHomology ℤ ((τ : ℤ) • (G ∘ₗ G')) LinearMap.id) :
    ∃ F F', EqOnHomology ℤ F G ∧ IsOutsideEquiv Z W (Equiv.refl _) S F F' := by
  have hd := raises_differential (isPlanar_diagram Z)
  have hd' := raises_differential (isPlanar_diagram W)
  have hc := comp_shiftPart (s := shiftBetween Z.diagram W.diagram) hd' hd hG
  have hc' : khovanovDifferential ℤ Z.diagram ∘ₗ
      ((σ : ℤ) • shiftPart (shiftBetween W.diagram Z.diagram) G') =
      ((σ : ℤ) • shiftPart (shiftBetween W.diagram Z.diagram) G') ∘ₗ
        khovanovDifferential ℤ W.diagram := by
    rw [LinearMap.comp_smul, LinearMap.smul_comp]
    exact congrArg _ (comp_shiftPart hd hd' hG')
  have hS : Equiv.refl (ℝ × ℝ) '' S = S := image_id S
  have hl : EqOnHomology ℤ (((σ : ℤ) • shiftPart (shiftBetween W.diagram Z.diagram) G') ∘ₗ
      shiftPart (shiftBetween Z.diagram W.diagram) G) LinearMap.id := by
    refine ((he'.zsmul σ).comp_right hc).trans ?_
    rw [LinearMap.smul_comp]
    exact ((he.comp_left hG').zsmul σ).trans hσ
  refine ⟨_, (σ : ℤ) • shiftPart (shiftBetween W.diagram Z.diagram) G', he, hm, ?_, hc, hc',
    keepsDegrees_of_raises raises_shiftPart,
    (keepsDegrees_of_raises raises_shiftPart).zsmul _, hk.shiftPart _, ?_, hl,
    eqOnHomology_comp_of_left (τ := τ * σ) hc hc' hl ?_⟩
  · rw [hS]; exact hm'
  · rw [hS]; exact (hk'.shiftPart _).zsmul _
  · rw [LinearMap.comp_smul, smul_smul, Units.val_mul, mul_assoc, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, mul_one]
    exact (((he.comp_right (comp_shiftPart hd hd' hG')).trans (he'.comp_left hG)).zsmul τ).trans hτ

end Equiv

/-! ### Values of isotopies -/

/-- A formal value of a cobordism of Euler characteristic zero agrees on homology with its part that
keeps the degrees. -/
theorem eqOnHomology_shiftPart_formalChains {P Q : Σ P : Diagram.PD, P.Orientation}
    {F : Knot.Frame P} {G : Knot.Frame Q} {S : Knot.LinkCobordism F.link G.link}
    (hS : AlgebraicTopology.eulerCharacteristic S.surface = 0)
    {ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram}
    (hψ : S.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ)) :
    EqOnHomology ℤ (shiftPart (shiftBetween F.drawnDiagram.diagram G.drawnDiagram.diagram)
      (formalChains ℤ ψ)) (formalChains ℤ ψ) := by
  obtain ⟨φ, ⟨H⟩, hφ⟩ := FurtherProofs.ExoticSurfaces.exists_isHomogeneousMap S hψ
  rw [hS, add_zero] at hφ
  have he := eqOnHomology_of_homotopy (R := ℤ) (isPlanar_diagram F.drawnDiagram)
    (isPlanar_diagram G.drawnDiagram) H
  exact (eqOnHomology_shiftPart (isPlanar_diagram _) (isPlanar_diagram _) he
    (raises_formalChains hφ)).trans he.symm

/-- The mirror images of a cobordism and its reverse that cancel do so too. -/
theorem isotopicB_mirror_stack_reverse {n m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {S : Knot.LinkCobordism L M}
    (hS : (Knot.LinkCobordism.cylinder L).IsotopicB (S.stack S.reverse)) :
    (Knot.LinkCobordism.cylinder L.mirror).IsotopicB
      ((mirrorCobordism S).stack (mirrorCobordism S.reverse)) :=
  ((mirrorCobordism_cylinder L).symm.comp (isotopicB_mirrorCobordism hS)).comp
    (mirrorCobordism_stack S S.reverse)

variable {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link}

/-- The values of a cobordism and its reverse that cancel do so on homology, up to one sign. -/
theorem exists_eqOnHomology_comp
    (hE : (Knot.LinkCobordism.cylinder X.link).IsotopicB (E.stack E.reverse))
    {ψ : drawnBracket (mirrorDrawn X) ⟶ drawnBracket (mirrorDrawn Y)}
    {ψ' : drawnBracket (mirrorDrawn Y) ⟶ drawnBracket (mirrorDrawn X)}
    (hψ : (mirrorCobordism E).toSlab.IsFormalValue (mirrorRecord X).frame.toDrawing
      (mirrorRecord Y).frame.toDrawing ((toKobUpToSign ℤ).map ψ))
    (hψ' : (mirrorCobordism E.reverse).toSlab.IsFormalValue (mirrorRecord Y).frame.toDrawing
      (mirrorRecord X).frame.toDrawing ((toKobUpToSign ℤ).map ψ')) :
    ∃ σ : ℤˣ, EqOnHomology ℤ ((σ : ℤ) • (formalChains ℤ ψ' ∘ₗ formalChains ℤ ψ)) LinearMap.id :=
  eqOnHomology_of_isIsotopicRelBoundary_stack ℤ (F := (mirrorRecord X).frame)
    (G := (mirrorRecord Y).frame)
    (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab (isotopicB_mirror_stack_reverse hE)) hψ hψ'

/-- A cobordism that its reverse cancels has Euler characteristic zero, and so has its mirror
image. -/
theorem eulerCharacteristic_mirror_of_isotopicB
    (hE : (Knot.LinkCobordism.cylinder X.link).IsotopicB (E.stack E.reverse)) :
    AlgebraicTopology.eulerCharacteristic (mirrorCobordism E).surface = 0 := by
  have h := Knot.LinkCobordism.eulerCharacteristic_congr hE
  rw [Knot.LinkCobordism.eulerCharacteristic_surface_stack, eulerCharacteristic_reverse_surface,
    Knot.LinkCobordism.eulerCharacteristic_of_traced _ (fun _ => X.link)
      (fun i => (X.link.contDiff i).comp contDiff_snd) fun _ _ _ => Iff.rfl] at h
  rw [eulerCharacteristic_mirrorCobordism]
  omega

/-- **Cobordisms that their reverses cancel** and that rest outside a disc have values that agree on
homology with equivalences that keep what lies outside a larger disc. -/
theorem exists_isOutsideEquiv_of_isotopicB
    (hE : (Knot.LinkCobordism.cylinder X.link).IsotopicB (E.stack E.reverse))
    (hE' : (Knot.LinkCobordism.cylinder Y.link).IsotopicB (E.reverse.stack E)) {c : ℝ × ℝ}
    {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (h : r₀ < r₁)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.roundDisc c r₀ →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier)) :
    ∃ ψ F F', (mirrorCobordism E).toSlab.IsFormalValue (mirrorRecord X).frame.toDrawing
        (mirrorRecord Y).frame.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
      EqOnHomology ℤ F (formalChains ℤ ψ) ∧
      IsOutsideEquiv (mirrorDrawn X) (mirrorDrawn Y) (Equiv.refl _) (Canon.roundDisc c r₁)ᶜ
        F F' := by
  have htop : ∀ x, (x, (1 : ℝ)) ∈ E.carrier ↔ x ∈ Y.link.carrier := fun x => by
    obtain ⟨ε, hε, ht⟩ := E.top'
    exact (ht 1 (by linarith)).1 x
  have hrest' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.roundDisc c r₀ →
      ((x, t) ∈ E.reverse.carrier ↔ x ∈ Y.link.carrier) := fun t ht x hx => by
    rw [Knot.LinkCobordism.mem_reverse_carrier, ← htop, hrest 1 ⟨zero_le_one, le_rfl⟩ x hx,
      hrest (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x hx]
  have hr : (Knot.LinkCobordism.cylinder Y.link).IsotopicB
      (E.reverse.stack E.reverse.reverse) := by
    rwa [Knot.LinkCobordism.reverse_reverse]
  obtain ⟨hm, ψ, hψ, hk⟩ := exists_isFormalValue_mirror E h₀ h hrest
  obtain ⟨hm', ψ', hψ', hk'⟩ := exists_isFormalValue_mirror E.reverse h₀ h hrest'
  have he := eqOnHomology_shiftPart_formalChains (F := (mirrorRecord X).frame)
    (G := (mirrorRecord Y).frame) (eulerCharacteristic_mirror_of_isotopicB hE) hψ
  have he' := eqOnHomology_shiftPart_formalChains (F := (mirrorRecord Y).frame)
    (G := (mirrorRecord X).frame) (eulerCharacteristic_mirror_of_isotopicB hr) hψ'
  obtain ⟨σ, hσ⟩ := exists_eqOnHomology_comp hE hψ hψ'
  obtain ⟨τ, hτ⟩ := exists_eqOnHomology_comp hr hψ' (by
    rwa [Knot.LinkCobordism.reverse_reverse])
  obtain ⟨F, F', hF⟩ := exists_isOutsideEquiv_of_comp hm hm'
    (khovanovDifferential_comp_formalChains ψ) (khovanovDifferential_comp_formalChains ψ')
    hk hk' he he' hσ hτ
  exact ⟨ψ, F, F', hψ, hF⟩

/-- **Isotopies that rest outside a disc** have values that agree on homology with equivalences that
keep what lies outside a larger disc. -/
theorem exists_isOutsideEquiv (hE : E.IsTrack) {c : ℝ × ℝ} {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (h : r₀ < r₁)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.roundDisc c r₀ →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier)) :
    ∃ ψ F F', (mirrorCobordism E).toSlab.IsFormalValue (mirrorRecord X).frame.toDrawing
        (mirrorRecord Y).frame.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
      EqOnHomology ℤ F (formalChains ℤ ψ) ∧
      IsOutsideEquiv (mirrorDrawn X) (mirrorDrawn Y) (Equiv.refl _) (Canon.roundDisc c r₁)ᶜ
        F F' :=
  exists_isOutsideEquiv_of_isotopicB hE.isotopicB_stack_reverse
    (by simpa [Knot.LinkCobordism.reverse_reverse] using hE.reverse.isotopicB_stack_reverse)
    h₀ h hrest

end KhRTwo

end

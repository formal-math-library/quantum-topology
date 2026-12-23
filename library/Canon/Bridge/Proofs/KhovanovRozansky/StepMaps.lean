import Canon.Bridge.Proofs.KhovanovRozansky.CircleMadeBy
import Canon.Bridge.Proofs.KhovanovRozansky.InsideClass
import Canon.Bridge.Proofs.KhovanovRozansky.IsotopyMadeBy
import Canon.Bridge.Proofs.KhovanovRozansky.SaddleMadeBy
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OutsideDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.Existence

/-!
# The morphisms of dressed steps are step maps

Between the isomorphisms of the two homologies the morphism of a step seen through relabellings is
the map of each step of a movie that has the same matchings.

## Main results

* `KhovanovRozansky.isStepMap_of_dressed`: the morphism of a dressed step;
* `KhovanovRozansky.isStepMap_of_isDressedClass`: the steps other than Reidemeister moves.
-/

noncomputable section

open CategoryTheory
open scoped DirectSum
open Canon.Bridge.KhovanovRozansky (exists_eq_discMatching isMadeBy_dress_inverse toLinkMarking
  toLinkMarking_ofLinkMarking discMatching homologyIso)
open Canon.LinkHomology (DressedStep)

namespace KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (DiagramMatching homologyObj exists_isSaddle
  exists_isStepMap)

variable {n : ℕ} {X Y : Σ P : Diagram.PD, P.Orientation} {s : Knot.MovieStep X Y}

/-- If a map is assigned on some matching made by a step, a morphism of homology that all maps
assigned on the matchings with the same disc induce is the map of the step. -/
theorem isStepMap_of_isLocallyAssignedMap {L : DiscMatching X Y}
    {φ : homologyObject n X ⟶ homologyObject n Y}
    (hs : ∃ F G E, ((Knot.Movie.nil X).snoc s).Represents F [] G E) (hL : L.IsMadeBy s)
    {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hg : L.IsLocallyAssignedMap n s.kind g)
    (hφ : ∀ L' : DiscMatching X Y, L'.IsMadeBy s → (s.kind = .reidemeister → L'.HasDiscOf L) →
      ∀ (g : L'.marking.Chain n →ₗ[ℚ] L'.marking'.Chain n)
        (f : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
          ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
            ∃ d, GradedModule.IsHomogeneous f d}),
        L'.IsAssignedMap n s.kind g → L'.Induces n (stepParity X Y s.kind) 0
            ((1 - (n : ℤ)) * stepEulerCharacteristic s.kind) g f.1 → φ = Quot.mk _ f) :
    IsStepMap n s φ := by
  obtain ⟨g, hg⟩ := hg.exists_isAssignedMap ⟨hL.1, hL.2.1,
    fun r r' h => ⟨(hL.2.2.1 r r' h).1, (hL.2.2.1 r r' h).2.1⟩, hL.2.2.2.1, hL.2.2.2.2.1⟩
  have hc : L.marking.IsChainMap n L.marking' (stepParity X Y s.kind) 0
      ((1 - (n : ℤ)) * stepEulerCharacteristic s.kind) g := by
    cases hk : s.kind <;> rw [hk] at hg
    case isotopy | reidemeister => exact (mul_zero (1 - (n : ℤ))).symm ▸ hg.2.1
    all_goals exact hg.2.2.1
  obtain ⟨f, hf, hi⟩ := DiscMatching.exists_induces_of_lift hL.2.1 hc
    (fun _ _ _ _ => LinkMarking.exists_isCycle_forget_eq hL.1)
    fun _ _ _ _ => DiscMatching.represents_zero_of_isCycleOver_zero hL.1 hL.2.1 hc
  exact ⟨hs, L, hL, ⟨g, ⟨f, _, hf⟩, hg, hφ L hL (fun _ => L.hasDiscOf_self) g _ hg hi, hf, hi⟩, hφ⟩

variable (hn : 0 < n)

include hn in
/-- The morphism of a dressed step is the map of a step of a movie all whose translated dressed
matchings are made by it. -/
theorem isStepMap_of_dressed
    (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
    (hs : ∃ F G E, ((Knot.Movie.nil X).snoc s).Represents F [] G E)
    (hk : μ.step.codeKind = s.kind)
    (hmade : ∀ {L₀ : DiagramMatching μ.source μ.target}, L₀.IsMadeBy μ.step →
      ∀ {m : LinkMarking X} {m' : LinkMarking Y} {h₁ h₂ σ τ α h₃ h₄ h₅},
        DiagramMatching.dress μ.pre μ.post L₀ =
          ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ →
        (discMatching m m' σ τ α).IsMadeBy s)
    (hback : ∀ {L₀ : DiagramMatching μ.source μ.target}, L₀.IsMadeBy μ.step →
      ∀ {m : LinkMarking X} {m' : LinkMarking Y} {h₁ h₂ σ τ α h₃ h₄ h₅},
        DiagramMatching.dress μ.pre μ.post L₀ =
          ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ →
        ∀ {ν : LinkMarking X} {ν' : LinkMarking Y} {k₁ k₂ σ' τ' α' k₃ k₄ k₅},
          (discMatching ν ν' σ' τ' α').IsMadeBy s →
          (s.kind = .reidemeister →
            (discMatching ν ν' σ' τ' α').HasDiscOf (discMatching m m' σ τ α)) →
          (DiagramMatching.dress μ.pre.inverse μ.post.inverse
            (⟨toLinkMarking X.2 ν, toLinkMarking Y.2 ν', k₁, k₂, σ', τ', α', k₃, k₄, k₅⟩ :
              DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))).IsMadeBy μ.step)
    {f : homologyObj n (X.1.toLinkDiagram X.2) ⟶ homologyObj n (Y.1.toLinkDiagram Y.2)}
    (hf : ∀ ρ₀ χ ρ₁, Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel μ.pre) ρ₀ →
      Canon.LinkHomology.KhovanovRozansky.IsStepMap n μ.step χ →
      Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel μ.post) ρ₁ →
      f = ρ₀.toProjHom ≫ χ.toProjHom ≫ ρ₁.toProjHom) :
    IsStepMap n s ((homologyIso n X).inv ≫ f ≫ (homologyIso n Y).hom) := by
  obtain ⟨L₀, hL₀, hx⟩ : ∃ L₀ : DiagramMatching μ.source μ.target, L₀.IsMadeBy μ.step ∧
      (s.kind = .saddle → L₀.HasExchangedArcs) := by
    rw [← hk]
    obtain ⟨S, T, pre, step, post⟩ := μ
    cases step with
    | saddle D b =>
      obtain ⟨L₀, hL₀, hx⟩ := exists_isSaddle b
      exact ⟨L₀, hL₀, fun _ => hx⟩
    | _ =>
      obtain ⟨-, L₀, -, hL₀, -⟩ := exists_isStepMap hn _
      exact ⟨L₀, hL₀, fun h => nomatch h⟩
  have hx' := fun h => (hx h).dress μ.pre μ.post
  rcases hd : DiagramMatching.dress μ.pre μ.post L₀ with ⟨ν, ν', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  rw [hd] at hx'
  obtain ⟨m, rfl⟩ : ∃ m, toLinkMarking X.2 m = ν := ⟨_, toLinkMarking_ofLinkMarking X.2 ν⟩
  obtain ⟨m', rfl⟩ : ∃ m, toLinkMarking Y.2 m = ν' := ⟨_, toLinkMarking_ofLinkMarking Y.2 ν'⟩
  have hL := hmade hL₀ hd
  obtain ⟨g, hg⟩ := exists_isLocallyAssignedMap_of_isMadeBy_dress_inverse hn μ hk hL
    (hback hL₀ hd hL fun _ => DiscMatching.hasDiscOf_self _)
    fun h => (hx' h).dress μ.pre.inverse μ.post.inverse
  refine isStepMap_of_isLocallyAssignedMap hs hL hg fun L' hL' hdisc g' f' hg' hf' => ?_
  obtain ⟨n₀, n₀', σ', τ', α', k₁, k₂, k₃, k₄, k₅, rfl⟩ := exists_eq_discMatching L' hL'.1 hL'.2.1
    fun r r' h => ⟨(hL'.2.2.1 r r' h).1, (hL'.2.2.1 r r' h).2.1⟩
  exact (class_eq_of_isAssignedMap (h₁ := k₁) (h₂ := k₂) (h₃ := k₃) (h₄ := k₄) (h₅ := k₅) hn μ hk hf
    hL' (hback hL₀ hd hL' hdisc) hg' hf').symm

include hn in
/-- The morphism of an isotopy, birth, death or saddle step is its map. -/
theorem isStepMap_of_isDressedClass
    {f : homologyObj n (X.1.toLinkDiagram X.2) ⟶ homologyObj n (Y.1.toLinkDiagram Y.2)}
    (hs : ∃ F G E, ((Knot.Movie.nil X).snoc s).Represents F [] G E)
    (h : IsDressedClass s f) (hk : s.kind ≠ .reidemeister) :
    IsStepMap n s ((homologyIso n X).inv ≫ f ≫ (homologyIso n Y).hom) := by
  obtain ⟨μ, hμ, hf⟩ := h
  refine isStepMap_of_dressed hn μ hs hμ.1 (fun hL _ _ _ _ _ _ _ _ _ _ h => ?_)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL' _ => isMadeBy_dress_inverse hμ hk hL') hf
  cases e : s.kind with
  | isotopy => exact Canon.Bridge.KhovanovRozansky.isMadeBy_discMatching_isotopy hμ e hL h
  | reidemeister => exact absurd e hk
  | birth => exact Canon.Bridge.KhovanovRozansky.isMadeBy_discMatching_birth hμ e hL h
  | death => exact Canon.Bridge.KhovanovRozansky.isMadeBy_discMatching_death hμ e hL h
  | saddle => exact Canon.Bridge.KhovanovRozansky.isMadeBy_discMatching_saddle hμ e hL h

end KhovanovRozansky

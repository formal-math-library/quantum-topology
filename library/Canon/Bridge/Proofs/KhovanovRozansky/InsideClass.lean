import Canon.Bridge.Proofs.KhovanovRozansky.InsideAlgebraic
import Canon.Bridge.Proofs.KhovanovRozansky.StepMatchingClass
import Canon.Lemmas.KhovanovRozansky.HomotopyInverse

/-!
# One class of homology for all isomorphisms linear over the outside of a disc

When all isomorphisms that are linear over the outside of a disc, with their inverses and
homotopies, induce one morphism of link homology up to nonzero factors, every morphism linear over
the outside that is an isomorphism of the complexes in the homotopy category induces it too.  So for
the map of link homology assigned to an isotopy of the plane or a Reidemeister move it does not
matter whether the inverse and the homotopies are linear over the outside as well.

## Main results

* `KhovanovRozansky.DiscMatching.homologyMap_eq_of_isInsideMap`.
* `KhovanovRozansky.class_eq_of_isAssignedMap`: the same for the maps assigned on a matching that
  undresses to a step.
-/

noncomputable section

open CategoryTheory
open scoped DirectSum

namespace KhovanovRozansky

namespace DiscMatching

variable {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y} {n : ℕ} {p : ZMod 2}
  {f g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}

/-- Sums of morphisms induce sums. -/
theorem Induces.add {q : ℤ}
    {φ ψ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)}
    (hφ : L.Induces n p 0 q f φ) (hψ : L.Induces n p 0 q g ψ)
    (hfg : L.marking.IsChainMap n L.marking' p 0 q (f + g)) :
    L.Induces n p 0 q (f + g) (φ + ψ) := by
  refine induces_zero_iff.2 ⟨hfg, fun ε i j v z hv => ?_⟩
  obtain ⟨z₁, e₁, r₁⟩ := (induces_zero_iff.1 hφ).2 ε i j v z hv
  obtain ⟨z₂, e₂, r₂⟩ := (induces_zero_iff.1 hψ).2 ε i j v z hv
  refine ⟨z₁ + z₂, by rw [LinearMap.add_apply, e₁, e₂, map_add], ?_⟩
  rw [LinearMap.add_apply, map_add]
  exact r₁.add r₂

/-- Maps of homology that give one morphism up to nonzero factors differ by one. -/
theorem exists_unit_of_mk_eq
    {φ ψ : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d}}
    (h : (Quot.mk _ φ : homologyObject n X ⟶ homologyObject n Y) = Quot.mk _ ψ) :
    ∃ u : ℚˣ, ψ.1 = u • φ.1 := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel _ _ h => exact h
  | refl φ => exact ⟨1, (one_smul _ _).symm⟩
  | symm φ ψ _ ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨u⁻¹, by rw [hu, inv_smul_smul]⟩
  | trans φ ψ χ _ _ h₁ h₂ =>
    obtain ⟨u, hu⟩ := h₁
    obtain ⟨v, hv⟩ := h₂
    exact ⟨v * u, by rw [hv, hu, mul_smul]⟩

/-- If all isomorphisms linear over the outside induce one morphism of homology, so does every
morphism linear over the outside that is an isomorphism of the two complexes in the homotopy
category. -/
theorem homologyMap_eq_of_isInsideMap (hm : ∀ l, 0 < L.marking.loopMarks l)
    (hm' : ∀ l, 0 < L.marking'.loopMarks l)
    (hE : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r'))
    (hf : L.IsLocalEquivalence n p f) (hg : L.IsInsideMap n p 0 0 g)
    (hg' : L.marking.IsHomotopyEquivalence n L.marking' p g)
    {φ : homologyObject n X ⟶ homologyObject n Y}
    (hφ : ∀ (e : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n)
      (ψ : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d}),
      L.IsLocalEquivalence n p e → L.Induces n p 0 0 e ψ.1 → Quot.mk _ ψ = φ)
    {ψ : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d}}
    (hψ : L.Induces n p 0 0 g ψ.1) : Quot.mk _ ψ = φ := by
  have hex : ∀ {e : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}, L.IsInsideMap n p 0 0 e →
      ∃ χ, GradedModule.IsHomogeneous χ ((0 : ℤ), (0 : ℤ)) ∧ L.Induces n p 0 0 e χ := fun he =>
    exists_induces_of_lift hm' he.isChainMap
      (fun _ _ _ _ => LinkMarking.exists_isCycle_forget_eq hm)
      fun _ _ _ _ => represents_zero_of_isCycleOver_zero hm hm' he.isChainMap
  obtain ⟨c, hc⟩ := Canon.Bridge.KhovanovRozansky.exists_isLocalEquivalence_add
    (m := L.marking) (m' := L.marking') hE hf hg
  obtain ⟨χ, hχ, hχ'⟩ := hex hf.1
  obtain ⟨ω, hω, hω'⟩ := hex hc.1
  have hs := hχ'.smul c (Canon.Bridge.KhovanovRozansky.isInsideMap_smul c hf.1).isChainMap
  have e : ω = ψ.1 + c • χ := Induces.eq hm hω' (hψ.add hs hc.1.isChainMap)
  obtain ⟨u, hu⟩ := exists_unit_of_mk_eq
    ((hφ f ⟨χ, _, hχ⟩ hf hχ').trans (hφ _ ⟨ω, _, hω⟩ hc hω').symm)
  have hψχ : ψ.1 = ((u : ℚ) - c) • χ := LinearMap.ext fun x => by
    have h : ψ.1 x + c • χ x = (u : ℚ) • χ x := LinearMap.congr_fun (e.symm.trans hu) x
    rw [LinearMap.smul_apply, sub_smul, ← h, add_sub_cancel_right]
  by_cases h0 : (u : ℚ) - c = 0
  · rw [h0, zero_smul] at hψχ
    exact (hg'.subsingleton_hom hm hm' (hψχ ▸ hψ)).elim _ _
  · rw [← hφ f ⟨χ, _, hχ⟩ hf hχ']
    exact (Quot.sound ⟨Units.mk0 _ h0, hψχ⟩).symm

/-- A matching has its own disc. -/
theorem hasDiscOf_self (L : DiscMatching X Y) : L.HasDiscOf L :=
  ⟨fun _ _ => .rfl, fun _ _ _ h => h, fun x x' h => ⟨x, x', h, rfl, rfl⟩⟩

end DiscMatching

open Canon.LinkHomology (DressedStep)
open Canon.LinkHomology.KhovanovRozansky (DiagramMatching homologyObj)
open Canon.Bridge.KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {s : Knot.MovieStep X Y}

/-- **An isomorphism of the whole complexes is enough.**  Every map assigned on a matching that is
made by the dressed step, once seen through the inverse relabellings, induces the morphism of the
dressed step. -/
theorem class_eq_of_isAssignedMap (hn : 0 < n)
    (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
    (hkind : μ.step.codeKind = s.kind) {f : homologyObj n (X.1.toLinkDiagram X.2) ⟶
      homologyObj n (Y.1.toLinkDiagram Y.2)}
    (hf : ∀ ρ₀ χ ρ₁, Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel μ.pre) ρ₀ →
      Canon.LinkHomology.KhovanovRozansky.IsStepMap n μ.step χ →
      Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel μ.post) ρ₁ →
      f = ρ₀.toProjHom ≫ χ.toProjHom ≫ ρ₁.toProjHom)
    {m : LinkMarking X} {m' : LinkMarking Y}
    {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
    {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
    {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
    {h₁ h₂ h₃ h₄ h₅} (hmade : (discMatching m m' σ τ α).IsMadeBy s)
    (hL₁ : (DiagramMatching.dress μ.pre.inverse μ.post.inverse
      (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ :
        DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))).IsMadeBy μ.step)
    {g : m.Chain n →ₗ[ℚ] m'.Chain n}
    {f₀ : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
        ∃ d, GradedModule.IsHomogeneous f d}}
    (hg : (discMatching m m' σ τ α).IsAssignedMap n s.kind g)
    (hind : (discMatching m m' σ τ α).Induces n (stepParity X Y s.kind) 0
      ((1 - (n : ℤ)) * stepEulerCharacteristic s.kind) g f₀.1) :
    (Quot.mk _ f₀ : homologyObject n X ⟶ homologyObject n Y) =
      (homologyIso n X).inv ≫ f ≫ (homologyIso n Y).hom := by
  have key := fun e ψ => class_eq_of_isMadeBy_dress_inverse (g := e) (f₀ := ψ) μ hkind hf hmade hL₁
  have hiso : s.kind = .isotopy ∨ s.kind = .reidemeister →
      (Quot.mk _ f₀ : homologyObject n X ⟶ homologyObject n Y) =
        (homologyIso n X).inv ≫ f ≫ (homologyIso n Y).hom := fun hs => by
    obtain ⟨e, he⟩ := exists_isLocalEquivalence_of_isMadeBy_dress_inverse hn μ (hkind ▸ hs) hL₁
    rcases hs with hs | hs <;> rw [hs] at key hg hind <;>
      rw [show (1 - (n : ℤ)) * stepEulerCharacteristic _ = 0 from mul_zero _] at key hind <;>
      exact DiscMatching.homologyMap_eq_of_isInsideMap hmade.1 hmade.2.1 hg.1.1 he hg.1.2.2.2.1 hg.2
        key hind
  cases hs : s.kind
  case isotopy | reidemeister => exact hiso (by simp [hs])
  all_goals exact key g f₀ (by rw [hs] at hg ⊢; exact hg) hind

end KhovanovRozansky

end

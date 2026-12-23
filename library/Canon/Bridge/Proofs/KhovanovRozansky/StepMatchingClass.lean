import Canon.Bridge.Proofs.KhovanovRozansky.CircleMadeBy
import Canon.Bridge.Proofs.KhovanovRozansky.DressedMorse
import Canon.Bridge.Proofs.KhovanovRozansky.HomologyInduces
import Canon.Bridge.Proofs.KhovanovRozansky.MarkedEquivalences
import Canon.Bridge.Proofs.KhovanovRozansky.MarkedTransferBack
import Canon.Bridge.Proofs.KhovanovRozansky.StepClass
import Canon.Bridge.Proofs.KhovanovRozansky.StepMatchingMaps
import Canon.Bridge.Proofs.KhovanovRozansky.Undressing
import Canon.Lemmas.KhovanovRozansky.MorseUnique
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Theory

/-!
# The class of a map assigned on a matching that undresses to a step

Whatever matching a map is assigned on, if the matching seen through the inverse relabellings of
a dressed step is made by the step that is dressed, the map induces the morphism of the dressed
step.

## Main results

* `KhovanovRozansky.class_eq_of_isMadeBy_dress_inverse`: all maps assigned on the matching.
-/

noncomputable section

open CategoryTheory GradedModule
open scoped DirectSum

namespace KhovanovRozansky

open Canon (LinkDiagram)
open Canon.LinkHomology (identityRelabelling DressedStep)
open Canon.LinkHomology.KhovanovRozansky (GradedMap DiagramMatching homologyObj resolutionParity
  resolutionParity_relabel exists_isStepMap_relabel)
open Canon.Bridge.KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {s : Knot.MovieStep X Y}

/-- Degrees add under composition of homogeneous maps. -/
theorem isHomogeneous_comp {L M N : ℤ × ℤ → ModuleCat.{0} ℚ}
    {f : DirectSum (ℤ × ℤ) (L ·) →ₗ[ℚ] DirectSum (ℤ × ℤ) (M ·)}
    {g : DirectSum (ℤ × ℤ) (M ·) →ₗ[ℚ] DirectSum (ℤ × ℤ) (N ·)} {d e : ℤ × ℤ}
    (hf : IsHomogeneous f d) (hg : IsHomogeneous g e) : IsHomogeneous (g ∘ₗ f) (d + e) :=
  fun i x => by
    obtain ⟨y, hy⟩ := hf i x
    obtain ⟨z, hz⟩ := hg (i + d) y
    rw [← add_assoc]
    exact ⟨z, by rw [LinearMap.comp_apply, hy, hz]⟩

/-- Without a critical point the parity of the resolutions changes with the crossings. -/
theorem resolutionParity_sub_of_move {D D' : LinkDiagram}
    (M : Canon.LinkHomology.ReidemeisterMove D D') :
    resolutionParity D' - resolutionParity D = (D.numCrossings : ZMod 2) + D'.numCrossings := by
  have erased : ∀ {S : Finset (Fin D'.numCrossings)} {old},
      D'.IsErasure S D.toUnorientedDiagram old →
      resolutionParity D' - resolutionParity D = (D.numCrossings : ZMod 2) + D'.numCrossings :=
    fun {S old} h => by
      have e := congrArg (Nat.cast : ℕ → ZMod 2) h.numCrossings_add
      rw [Nat.cast_add] at e
      rw [Canon.LinkHomology.KhovanovRozansky.resolutionParity_sub_of_isErasure h, ← e,
        ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  cases M with
  | one M => exact erased M.isErasure
  | two M => exact erased M.isErasure
  | three M =>
    rw [Canon.LinkHomology.KhovanovRozansky.resolutionParity_three M, sub_self,
      ← M.numCrossings_eq, CharTwo.add_self_eq_zero]
  | mirrorThree M =>
    rw [Canon.LinkHomology.KhovanovRozansky.resolutionParity_mirrorThree M, sub_self,
      show D'.numCrossings = D.numCrossings from M.numCrossings_eq.symm,
      CharTwo.add_self_eq_zero]

/-- A relabelling keeps both. -/
theorem resolutionParity_sub_eq_of_equiv {D D' : LinkDiagram}
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (h : resolutionParity D = resolutionParity D' ∨ resolutionParity D' = resolutionParity D) :
    resolutionParity D' - resolutionParity D = (D.numCrossings : ZMod 2) + D'.numCrossings := by
  rw [show D.numCrossings = D'.numCrossings by simpa using Fintype.card_congr e,
    CharTwo.add_self_eq_zero, sub_eq_zero]
  exact h.elim Eq.symm id

/-- A map of translated cubes transfers to one that induces, between the isomorphisms of the
homologies, the same class. -/
theorem exists_induces_transferMap {m : LinkMarking X} {m' : LinkMarking Y}
    {h₁ : ∀ k, 0 < (toLinkMarking X.2 m).circleMarks k}
    {h₂ : ∀ k, 0 < (toLinkMarking Y.2 m').circleMarks k}
    {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
    {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
    {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
    {h₃ h₄ h₅} {p : ZMod 2} {q : ℤ}
    {F : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain}
    (hF : DiagramMatching.IsChainMap (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ n p q F)
    (hp : resolutionParity (X.1.toLinkDiagram X.2) + p =
      resolutionParity (Y.1.toLinkDiagram Y.2))
    {ψ : GradedMap n (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}
    (hψ : DiagramMatching.Induces
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ n q F ψ) :
    ∃ f : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d},
      (discMatching m m' σ τ α).Induces n p 0 q (transferMap n h₁ h₂ F) f.1 ∧
      (Quot.mk _ f : homologyObject n X ⟶ homologyObject n Y) =
        (homologyIso n X).inv ≫ ψ.toProjHom ≫ (homologyIso n Y).hom := by
  have hc : ((closingSign m : ℚ) * closingSign m') ≠ 0 := by
    have := fun (Z : Σ P : Diagram.PD, P.Orientation) (μ : LinkMarking Z) =>
      left_ne_zero_of_mul_eq_one (by rw [← Int.cast_mul, closingSign_mul_self, Int.cast_one] :
        (closingSign μ : ℚ) * closingSign μ = 1)
    exact mul_ne_zero (this X m) (this Y m')
  have hh : IsHomogeneous (((closingSign m : ℚ) * closingSign m') •
      ((totalEquiv n Y).toLinearMap ∘ₗ ψ.total ∘ₗ (totalEquiv n X).symm.toLinearMap))
      ((0 : ℤ), q) := fun a x => by
    have h := isHomogeneous_comp
      (isHomogeneous_comp (isHomogeneous_totalEquiv_symm n X) ψ.isHomogeneous_total)
      (isHomogeneous_totalEquiv n Y)
    rw [zero_add, add_zero, hψ.1] at h
    obtain ⟨y, hy⟩ := h a x
    exact ⟨_, (congrArg _ hy).trans (map_smul _ _ y).symm⟩
  exact ⟨⟨_, _, hh⟩, induces_transferMap hF hp hψ,
    (Quot.sound ⟨Units.mk0 _ hc, rfl⟩ : (homologyIso n X).inv ≫ ψ.toProjHom ≫
      (homologyIso n Y).hom = _).symm⟩

/-- A map assigned on a matching that is made by the dressed step, once seen through the inverse
relabellings, induces the morphism of the dressed step. -/
theorem class_eq_of_isMadeBy_dress_inverse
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
    (hg : (discMatching m m' σ τ α).IsLocallyAssignedMap n s.kind g)
    (hind : (discMatching m m' σ τ α).Induces n (stepParity X Y s.kind) 0
      ((1 - (n : ℤ)) * stepEulerCharacteristic s.kind) g f₀.1) :
    (Quot.mk _ f₀ : homologyObject n X ⟶ homologyObject n Y) =
      (homologyIso n X).inv ≫ f ≫ (homologyIso n Y).hom := by
  have hmatch : (discMatching m m' σ τ α).MatchesOutside :=
    ⟨hmade.1, hmade.2.1, fun r r' h => ⟨(hmade.2.2.1 r r' h).1, (hmade.2.2.1 r r' h).2.1⟩,
      hmade.2.2.2.1, hmade.2.2.2.2.1⟩
  have hshape : (discMatching m m' σ τ α).HasShape s.kind := hmade.2.2.2.2.2.2.2
  obtain ⟨S, T, pre, step, post⟩ := μ
  dsimp only at *
  let L₀ : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2) :=
    ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  -- a map of the translated cubes that induces `φ` and is dressed to a map of the step
  suffices key : ∀ (p : ZMod 2)
      (F : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain),
      L₀.IsChainMap n p ((1 - (n : ℤ)) * step.degree) F →
      resolutionParity (X.1.toLinkDiagram X.2) + p = resolutionParity (Y.1.toLinkDiagram Y.2) →
      (∀ χ, (DiagramMatching.dress pre.inverse post.inverse L₀).Induces n
          ((1 - (n : ℤ)) * step.degree) (DiagramMatching.dressMap pre.inverse post.inverse L₀ F) χ →
        Canon.LinkHomology.KhovanovRozansky.IsStepMap n step χ) →
      (∀ (f₁ : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
          ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
            ∃ d, GradedModule.IsHomogeneous f d}),
        (discMatching m m' σ τ α).Induces n p 0 ((1 - (n : ℤ)) * step.degree)
          (transferMap n h₁ h₂ F) f₁.1 →
        (Quot.mk _ f₀ : homologyObject n X ⟶ homologyObject n Y) = Quot.mk _ f₁) →
      (Quot.mk _ f₀ : homologyObject n X ⟶ homologyObject n Y) =
        (homologyIso n X).inv ≫ f ≫ (homologyIso n Y).hom by
    cases step with
    | move M =>
      have hc : s.kind = .reidemeister := hkind.symm
      have hp : stepParity X Y s.kind = resolutionParity T - resolutionParity S := by
        rw [hc, resolutionParity_sub_of_move M,
          show S.numCrossings = X.1.numCrossings from (Fin.equiv_iff_eq.1 ⟨pre.crossing⟩).symm,
          show T.numCrossings = Y.1.numCrossings from Fin.equiv_iff_eq.1 ⟨post.crossing⟩]
        rfl
      have hg' : (discMatching m m' σ τ α).IsLocalEquivalence n
          (resolutionParity T - resolutionParity S) g := by
        rw [hc] at hg hp
        rw [← hp]
        exact hg
      have hF := isHomotopyEquivalence_transferBack (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄)
        (h₅ := h₅) hg'
      refine key _ _ ((mul_zero (1 - (n : ℤ))).symm ▸ hF.1) ?_
        (fun χ hχ => ⟨_, _, hL₁, hF.dress pre.inverse post.inverse L₀,
          (mul_zero (1 - (n : ℤ))) ▸ hχ⟩) fun f₁ hf₁ => congrArg (Quot.mk _) (Subtype.ext ?_)
      · rw [resolutionParity_relabel post, resolutionParity_relabel pre, add_sub_cancel]
      erw [transferMap_transferBack] at hf₁
      rw [hp, hc] at hind
      exact DiscMatching.Induces.eq hmade.1 hind hf₁
    | unmove M =>
      have hc : s.kind = .reidemeister := hkind.symm
      have hp : stepParity X Y s.kind = resolutionParity T - resolutionParity S := by
        rw [hc, show resolutionParity T - resolutionParity S =
            (S.numCrossings : ZMod 2) + T.numCrossings by
            rw [← neg_sub, ZMod.neg_eq_self_mod_two, resolutionParity_sub_of_move M, add_comm],
          show S.numCrossings = X.1.numCrossings from (Fin.equiv_iff_eq.1 ⟨pre.crossing⟩).symm,
          show T.numCrossings = Y.1.numCrossings from Fin.equiv_iff_eq.1 ⟨post.crossing⟩]
        rfl
      have hg' : (discMatching m m' σ τ α).IsLocalEquivalence n
          (resolutionParity T - resolutionParity S) g := by
        rw [hc] at hg hp
        rw [← hp]
        exact hg
      have hF := isHomotopyEquivalence_transferBack (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄)
        (h₅ := h₅) hg'
      refine key _ _ ((mul_zero (1 - (n : ℤ))).symm ▸ hF.1) ?_
        (fun χ hχ => ⟨_, _, hL₁, hF.dress pre.inverse post.inverse L₀,
          (mul_zero (1 - (n : ℤ))) ▸ hχ⟩) fun f₁ hf₁ => congrArg (Quot.mk _) (Subtype.ext ?_)
      · rw [resolutionParity_relabel post, resolutionParity_relabel pre, add_sub_cancel]
      erw [transferMap_transferBack] at hf₁
      rw [hp, hc] at hind
      exact DiscMatching.Induces.eq hmade.1 hind hf₁
    | relabel e =>
      have hc : s.kind = .isotopy := hkind.symm
      have hcross : (X.1.numCrossings : ZMod 2) + Y.1.numCrossings = 0 := by
        rw [← show X.1.numCrossings = Y.1.numCrossings from Fin.equiv_iff_eq.1
          ⟨pre.crossing.trans (e.crossing.trans post.crossing)⟩, CharTwo.add_self_eq_zero]
      have hp : stepParity X Y s.kind = 0 := by rw [hc]; exact hcross
      have hg' : (discMatching m m' σ τ α).IsLocalEquivalence n 0 g := by
        rw [hc] at hg hp
        rw [← hp]
        exact hg
      have hF := isHomotopyEquivalence_transferBack (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄)
        (h₅ := h₅) hg'
      refine key 0 _ ((mul_zero (1 - (n : ℤ))).symm ▸ hF.1) ?_
        (fun χ hχ => (Canon.LinkHomology.KhovanovRozansky.isStepMap_relabel_iff n).2
          ⟨_, _, hL₁, hF.dress pre.inverse post.inverse L₀, (mul_zero (1 - (n : ℤ))) ▸ hχ⟩)
        fun f₁ hf₁ => congrArg (Quot.mk _) (Subtype.ext ?_)
      · rw [add_zero, resolutionParity_relabel post, resolutionParity_relabel e,
          resolutionParity_relabel pre]
      erw [transferMap_transferBack] at hf₁
      rw [hp, hc] at hind
      exact DiscMatching.Induces.eq hmade.1 hind hf₁
    | birth E =>
      obtain ⟨F, hF, hU, hU'⟩ := exists_isUnitMap_undress (n := n) hL₁
      refine key 1 F hF ?_ (fun χ hχ => ⟨_, _, hL₁, ⟨1, one_ne_zero, by rwa [one_smul]⟩, hχ⟩)
        fun f₁ hf₁ => ?_
      · rw [resolutionParity_relabel post,
          Canon.LinkHomology.KhovanovRozansky.resolutionParity_addCircle,
          resolutionParity_relabel pre]
      have hc : s.kind = .birth := hkind.symm
      rw [hc] at hind hg hshape
      exact DiscMatching.homologyMap_eq_of_isMorseMap hmade (hc ▸ hg)
        (hc ▸ ⟨hmatch, hshape, (isInsideMap_transferMap hF).isChainMap, hU⟩) hind hf₁
    | death E =>
      obtain ⟨F, hF, hU, hU'⟩ := exists_isTraceMap_undress (n := n) hL₁
      refine key 1 F hF ?_ (fun χ hχ => ⟨_, _, hL₁,
        ⟨Units.mk0 _ (inv_ne_zero n.cast_add_one_ne_zero), hU'⟩, hχ⟩) fun f₁ hf₁ => ?_
      · rw [resolutionParity_relabel post, ← resolutionParity_relabel pre,
          Canon.LinkHomology.KhovanovRozansky.resolutionParity_addCircle, add_assoc,
          CharTwo.add_self_eq_zero, add_zero]
      have hc : s.kind = .death := hkind.symm
      rw [hc] at hind hg hshape
      exact DiscMatching.homologyMap_eq_of_isMorseMap hmade (hc ▸ hg)
        (hc ▸ ⟨hmatch, hshape, (isInsideMap_transferMap hF).isChainMap, hU⟩) hind hf₁
    | saddle D b =>
      have hc : s.kind = .saddle := hkind.symm
      rw [hc] at hind hg hshape
      obtain ⟨F, hF, hU, hU'⟩ := exists_isSaddleMap_undress (n := n) hL₁ hg.2.2.2.choose_spec.2
      refine key 1 F hF ?_ (fun χ hχ => ⟨_, _, hL₁, ⟨1, one_ne_zero, by rwa [one_smul]⟩, hχ⟩)
        fun f₁ hf₁ => ?_
      · rw [resolutionParity_relabel post,
          Canon.LinkHomology.KhovanovRozansky.resolutionParity_saddle,
          resolutionParity_relabel pre]
      exact DiscMatching.homologyMap_eq_of_isMorseMap hmade (hc ▸ hg)
        (hc ▸ ⟨hmatch, hshape, (isInsideMap_transferMap hF).isChainMap, 0,
          MatrixFactorization.HasDegree.zero _, hU⟩) hind hf₁
  intro p F hF hp hstep hφ₁
  obtain ⟨ψ, hψ⟩ := hF.exists_induces hp
  obtain ⟨f₁, hf₁, he⟩ := exists_induces_transferMap hF hp hψ
  rw [hφ₁ f₁ hf₁, he]
  obtain ⟨ρ₀, hρ₀, -⟩ := exists_isStepMap_relabel n pre
  obtain ⟨ρ₁, hρ₁, -⟩ := exists_isStepMap_relabel n post
  obtain ⟨σ₀, hσ₀, -⟩ := exists_isStepMap_relabel n pre.inverse
  obtain ⟨σ₁, hσ₁, -⟩ := exists_isStepMap_relabel n post.inverse
  obtain ⟨a, ha, hχ⟩ := hψ.exists_dress pre.inverse post.inverse L₀ hF hp hσ₀ hσ₁
  obtain ⟨u, hu, e₀⟩ := (Canon.LinkHomology.KhovanovRozansky.IsStepMap.relabel_comp (M := pre)
    (N := pre.inverse) (P := identityRelabelling _)
    (fun c => (pre.crossing.symm_apply_apply c).symm)
    (fun k => (pre.circle.symm_apply_apply k).symm) hρ₀ hσ₀).exists_eq_smul_id rfl rfl
  obtain ⟨v, hv, e₁⟩ := (Canon.LinkHomology.KhovanovRozansky.IsStepMap.relabel_comp
    (M := post.inverse) (N := post) (P := identityRelabelling _)
    (fun c => (post.crossing.apply_symm_apply c).symm)
    (fun k => (post.circle.apply_symm_apply k).symm) hσ₁ hρ₁).exists_eq_smul_id rfl rfl
  refine congrArg (fun t => (homologyIso n X).inv ≫ t ≫ (homologyIso n Y).hom) (Eq.symm ?_)
  rw [hf ρ₀ _ ρ₁ hρ₀ (hstep _ hχ) hρ₁, GradedMap.toProjHom_smul ha, GradedMap.toProjHom_comp,
    GradedMap.toProjHom_comp]
  simp only [Category.assoc]
  rw [← GradedMap.toProjHom_comp σ₁, e₁, ← Category.assoc ρ₀.toProjHom,
    ← GradedMap.toProjHom_comp, e₀, GradedMap.toProjHom_smul hu, GradedMap.toProjHom_smul hv,
    GradedMap.toProjHom_id, GradedMap.toProjHom_id, Category.id_comp, Category.comp_id]

/-- On a matching that is made by a dressed step without handles, once seen through the inverse
relabellings, there is an isomorphism inside the disc. -/
theorem exists_isLocalEquivalence_of_isMadeBy_dress_inverse (hn : 0 < n)
    (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
    (hkind : μ.step.codeKind = .isotopy ∨ μ.step.codeKind = .reidemeister)
    {m : LinkMarking X} {m' : LinkMarking Y}
    {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
    {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
    {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
    {h₁ h₂ h₃ h₄ h₅} (hL : (DiagramMatching.dress μ.pre.inverse μ.post.inverse
      (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ :
        DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))).IsMadeBy μ.step) :
    ∃ g, (discMatching m m' σ τ α).IsLocalEquivalence n
      (X.1.numCrossings + Y.1.numCrossings : ZMod 2) g := by
  obtain ⟨S, T, pre, step, post⟩ := μ
  dsimp only at *
  rw [show X.1.numCrossings = S.numCrossings from Fin.equiv_iff_eq.1 ⟨pre.crossing⟩,
    show Y.1.numCrossings = T.numCrossings from (Fin.equiv_iff_eq.1 ⟨post.crossing⟩).symm]
  obtain ⟨χ, M, f, hM, hf, hχ⟩ := Canon.LinkHomology.KhovanovRozansky.exists_isStepMap hn step
  suffices key : resolutionParity T - resolutionParity S =
      (S.numCrossings : ZMod 2) + T.numCrossings ∧
        M.IsHomotopyEquivalence n (resolutionParity T - resolutionParity S) f ∧
        step.degree = 0 by
    obtain ⟨hp, hf, hq⟩ := key
    rw [hq, mul_zero] at hχ
    obtain ⟨g, hg, -⟩ := DiagramMatching.exists_isHomotopyEquivalence_of_isMadeBy hL hM hf
      (add_sub_cancel _ _) hχ
    obtain ⟨F, hF, -⟩ := DiagramMatching.exists_dressMap_eq pre.inverse post.inverse _ hg
    exact hp ▸ ⟨_, isLocalEquivalence_transferMap hF⟩
  cases step with
  | relabel e =>
    exact ⟨resolutionParity_sub_eq_of_equiv e.crossing (.inr (resolutionParity_relabel e)), hf, rfl⟩
  | move N => exact ⟨resolutionParity_sub_of_move N, hf, rfl⟩
  | unmove N => exact ⟨by rw [← neg_sub, ZMod.neg_eq_self_mod_two, resolutionParity_sub_of_move N,
      add_comm], hf, rfl⟩
  | birth => exact hkind.elim (fun h => nomatch h) fun h => nomatch h
  | death => exact hkind.elim (fun h => nomatch h) fun h => nomatch h
  | saddle => exact hkind.elim (fun h => nomatch h) fun h => nomatch h

/-- On a matching that is made by a dressed step, once seen through the inverse relabellings, there
is an assigned map; for a saddle the arcs inside must exchange their heads. -/
theorem exists_isLocallyAssignedMap_of_isMadeBy_dress_inverse (hn : 0 < n)
    (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
    (hkind : μ.step.codeKind = s.kind) {m : LinkMarking X} {m' : LinkMarking Y}
    {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
    {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
    {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
    {h₁ h₂ h₃ h₄ h₅} (hmade : (discMatching m m' σ τ α).IsMadeBy s)
    (hL : (DiagramMatching.dress μ.pre.inverse μ.post.inverse
      (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ :
        DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))).IsMadeBy μ.step)
    (hx : s.kind = .saddle → (DiagramMatching.dress μ.pre.inverse μ.post.inverse
      (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ :
        DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))).HasExchangedArcs) :
    ∃ g, (discMatching m m' σ τ α).IsLocallyAssignedMap n s.kind g := by
  have hmatch : (discMatching m m' σ τ α).MatchesOutside :=
    ⟨hmade.1, hmade.2.1, fun r r' h => ⟨(hmade.2.2.1 r r' h).1, (hmade.2.2.1 r r' h).2.1⟩,
      hmade.2.2.2.1, hmade.2.2.2.2.1⟩
  have hshape : (discMatching m m' σ τ α).HasShape s.kind := hmade.2.2.2.2.2.2.2
  have hiso := exists_isLocalEquivalence_of_isMadeBy_dress_inverse (n := n) hn μ (hL := hL)
  rw [← hkind] at hx hshape ⊢
  obtain ⟨S, T, pre, step, post⟩ := μ
  dsimp only at *
  cases step with
  | relabel e => exact hiso (.inl rfl)
  | move M => exact hiso (.inr rfl)
  | unmove M => exact hiso (.inr rfl)
  | birth E =>
    obtain ⟨F, hF, hU, -⟩ := exists_isUnitMap_undress (n := n) hL
    exact ⟨_, hmatch, hshape, (isInsideMap_transferMap hF).isChainMap, hU⟩
  | death E =>
    obtain ⟨F, hF, hU, -⟩ := exists_isTraceMap_undress (n := n) hL
    exact ⟨_, hmatch, hshape, (isInsideMap_transferMap hF).isChainMap, hU⟩
  | saddle D b =>
    obtain ⟨F, hF, hU, -⟩ := exists_isSaddleMap_undress_of_hasExchangedArcs (n := n) hL (hx rfl)
    exact ⟨_, hmatch, hshape, (isInsideMap_transferMap hF).isChainMap, 0,
      MatrixFactorization.HasDegree.zero _, hU⟩

end KhovanovRozansky

end

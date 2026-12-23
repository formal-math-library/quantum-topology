import Canon.Lemmas.FiniteTypeFoundations.Join.GluingSymmetrization
import Canon.Lemmas.Jacobi.Forest.Components

/-!
# Joining intervals, read among open diagrams

Through the symmetrisation, joining intervals is a map of open diagrams: gluing into the preimage
of the chord kernel. Every component of that preimage has a leg on the skeleton side.

## Main definitions and results

* `FiniteTypeFoundations.joinPlain`: joining, read among open diagrams.
* `FiniteTypeFoundations.kernelPreimage`: the preimage of the chord kernel.
* `FiniteTypeFoundations.joinPlain_of`, `kernelPreimage_mem_span_skeletonReach`.
* `FiniteTypeFoundations.symmetrizeClose_joinPlain`: it gives lifts of joined series.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram

variable {S Y : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y] {c : S → List Y}

/-- Every vertex is linked to a leg on the skeleton side. -/
def SkeletonReach (E : TangleDiagram (S ⊕ Y)) : Prop :=
  ∀ a, ∃ s, ∃ l ∈ E.legs (Sum.inl s), E.graph.Linked a (Sum.inr l)

omit [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y] in
/-- Merging two legs of one site of the skeleton side keeps this. -/
theorem SkeletonReach.fuse {E : TangleDiagram (S ⊕ Y)} (hE : SkeletonReach E) {p q : E.L}
    (hpq : p ≠ q) {s : S} (hp : p ∈ E.legs (Sum.inl s)) : SkeletonReach (E.fuse p q hpq) := by
  intro b
  obtain ⟨a, rfl⟩ : ∃ a, E.fuseVertex q a = b := by
    rcases b with (_ | v) | ⟨l, hl⟩
    · exact ⟨Sum.inr q, E.fuseVertex_inr_self⟩
    · exact ⟨Sum.inl v, rfl⟩
    · exact ⟨Sum.inr l, E.fuseVertex_inr_of_ne hl⟩
  obtain ⟨s', l, hl, hlink⟩ := hE a
  by_cases hlq : l = q
  · subst hlq
    refine ⟨s, ⟨p, hpq⟩, List.mem_filterMap.mpr ⟨p, hp, dif_pos hpq⟩, ?_⟩
    have h1 := (E.linked_fuse hpq hlink).trans (E.linked_fuseVertex_inr hpq).symm
    rwa [E.fuseVertex_inr_of_ne hpq] at h1
  · refine ⟨s', ⟨l, hlq⟩, List.mem_filterMap.mpr ⟨l, hl, dif_pos hlq⟩, ?_⟩
    have h1 := E.linked_fuse hpq hlink
    rwa [E.fuseVertex_inr_of_ne hlq] at h1

omit [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y] in
/-- The chord kernel has this property. -/
theorem skeletonReach_chordKernel (D : TangleDiagram Y) (hc : IsCutting c) :
    SkeletonReach (chordKernel D hc) := by
  rintro (v | z)
  · exact v.elim
  have key : ∀ x : D.L, ∃ s, (Sum.inl x : (chordKernel D hc).L) ∈
      (chordKernel D hc).legs (Sum.inl s) := fun x => by
    obtain ⟨s, hs⟩ := (D.join c hc).legs_cover x
    exact ⟨s, List.mem_map.mpr ⟨x, hs, rfl⟩⟩
  rcases z with x | x
  · obtain ⟨s, hs⟩ := key x
    exact ⟨s, _, hs, Linked.refl _ _⟩
  · obtain ⟨s, hs⟩ := key x
    refine ⟨s, _, hs, ?_⟩
    exact (chordKernel D hc).graph.linked_pair (Sum.inr (Sum.inr x))

variable (S Y) in
/-- The symmetrisation of the skeleton colours as an isomorphism. -/
def kernelEquiv :
    TangleSpace ℚ (kernelKinds (Y := Y) fun _ : S => SiteKind.asterisk) ≃ₗ[ℚ]
      TangleSpace ℚ (kernelKinds (Y := Y) (skeletonKinds fun _ : S => false)) :=
  symmetrizationEquiv ℚ (skeletonSites S Y) _ _ nodup_skeletonSites
    (fun t ht => by
      rcases t with s | y
      · exact ⟨rfl, rfl⟩
      · exact absurd (mem_skeletonSites.mp ht) (by simp))
    (fun t ht => by
      rcases t with s | y
      · exact absurd (mem_skeletonSites.mpr rfl) ht
      · rfl)
    (fun t h => by rcases t with s | y <;> cases h)

omit [Fintype Y] in
theorem kernelEquiv_apply
    (x : TangleSpace ℚ (kernelKinds (Y := Y) fun _ : S => SiteKind.asterisk)) :
    kernelEquiv S Y x = kernelSymmetrization x :=
  rfl

variable (hc : IsJoining (skeletonKinds fun _ : Y => false) (skeletonKinds fun _ : S => false) c)

/-- The preimage of the chord kernel of a diagram under the symmetrisation. -/
def kernelPreimage (D : TangleDiagram Y) :
    TangleSpace ℚ (kernelKinds (Y := Y) fun _ : S => SiteKind.asterisk) :=
  (kernelEquiv S Y).symm (TangleSpace.of ℚ _ (chordKernel D hc.toIsCutting))

omit [Fintype Y] in
/-- In the preimage every component has a leg on the skeleton side. -/
theorem kernelPreimage_mem_span_skeletonReach (D : TangleDiagram Y) :
    kernelPreimage hc D ∈ Submodule.span ℚ {x | ∃ E : TangleDiagram (S ⊕ Y),
      SkeletonReach E ∧ x = TangleSpace.of ℚ _ E} :=
  symmetrizationEquiv_symm_mem_span _ _ _ _
    (fun E t p q hpq hE ht hp _ => by
      rcases t with s | y
      · exact hE.fuse hpq hp
      · exact absurd (mem_skeletonSites.mp ht) (by simp))
    (Submodule.subset_span ⟨_, skeletonReach_chordKernel D hc.toIsCutting, rfl⟩)

/-- Joining intervals, read among open diagrams through the symmetrisation. -/
def joinPlain :
    TangleSpace ℚ (fun _ : Y => SiteKind.asterisk) →ₗ[ℚ]
      TangleSpace ℚ (fun _ : S => SiteKind.asterisk) :=
  (intervalEquiv (X := S)).symm.toLinearMap.comp
    ((joinSpace ℚ hc).comp (intervalEquiv (X := Y)).toLinearMap)

/-- Joining after symmetrisation is symmetrisation of `joinPlain`. -/
theorem intervalEquiv_joinPlain (x : TangleSpace ℚ (fun _ : Y => SiteKind.asterisk)) :
    intervalEquiv (joinPlain hc x) = joinSpace ℚ hc (intervalEquiv x) :=
  LinearEquiv.apply_symm_apply _ _

/-- **Joining is gluing into the preimage of the chord kernel.** -/
theorem joinPlain_of (D : TangleDiagram Y) :
    joinPlain hc (TangleSpace.of ℚ _ D) = (∏ y, ((D.numLegs y).factorial : ℚ)⁻¹) •
      kernelGluing Y (fun _ : S => SiteKind.asterisk) (kernelPreimage hc D)
        (TangleSpace.of ℚ _ D) := by
  apply (intervalEquiv (X := S)).injective
  rw [intervalEquiv_joinPlain, map_smul, ← kernelGluing_kernelSymmetrization,
    ← kernelEquiv_apply, kernelPreimage, LinearEquiv.apply_symm_apply]
  exact joinSpace_intervalEquiv_of hc D

/-- Joining a lift gives a lift of the joined element. -/
theorem symmetrizeClose_joinPlain (closedS : S → Bool) (closedY : Y → Bool)
    (hc' : IsJoining (skeletonKinds closedY) (skeletonKinds closedS) c)
    (x : TangleSpace ℚ (fun _ : Y => SiteKind.asterisk)) :
    symmetrizeClose closedS (joinPlain hc x) = joinSpace ℚ hc' (symmetrizeClose closedY x) := by
  have hS : ∀ (s : S), skeletonKinds closedS s = skeletonKinds (fun _ : S => false) s ∨
      (skeletonKinds (fun _ : S => false) s = SiteKind.interval ∧
        skeletonKinds closedS s = SiteKind.circle) := fun s => by
    cases h : closedS s <;> simp [skeletonKinds, h]
  have hT : ∀ (y : Y), skeletonKinds closedY y = skeletonKinds (fun _ : Y => false) y ∨
      (skeletonKinds (fun _ : Y => false) y = SiteKind.interval ∧
        skeletonKinds closedY y = SiteKind.circle) := fun y => by
    cases h : closedY y <;> simp [skeletonKinds, h]
  exact (congrArg (TangleSpace.closeStrands ℚ (skeletonKinds fun _ : S => false)
    (skeletonKinds closedS) hS) (intervalEquiv_joinPlain hc x)).trans
      (closeStrands_joinSpace hT hS hc hc' (intervalEquiv x))

/-- Joining intervals, read among open diagrams, keeps the degree. -/
theorem joinPlain_mem_degreePart {d : ℕ} {x : TangleSpace ℚ (fun _ : Y => SiteKind.asterisk)}
    (hx : x ∈ TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk) d) :
    joinPlain hc x ∈ TangleSpace.degreePart ℚ (fun _ : S => SiteKind.asterisk) d := by
  refine intervalEquiv_symm_mem_degreePart (X := S) ?_
  refine (Submodule.span_le
    (p := (TangleSpace.degreePart ℚ (skeletonKinds fun _ : S => false) d).comap
      ((joinSpace ℚ hc).comp (intervalEquiv (X := Y)).toLinearMap))).mpr ?_ hx
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    intervalEquiv_of, map_smul, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun π _ => ?_)
  rw [joinSpace_of]
  exact Submodule.subset_span ⟨_, hD, rfl⟩

end FiniteTypeFoundations

end

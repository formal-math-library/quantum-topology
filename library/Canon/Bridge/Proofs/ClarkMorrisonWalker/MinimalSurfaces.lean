/-
Minimal surfaces inside a diagram, read on relabelled codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexSlide
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexStates
import Canon.Bridge.Proofs.ClarkMorrisonWalker.BigonEntries
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MinimalSeams
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MinimalTransport
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelabelledSurfaces

/-!
# Minimal surfaces inside a diagram and on relabelled codes

Let relabellings of the codes of two diagrams that differ in a hole carry the outer points, the
crossings of the hole and the crossings outside it to given ones.  The surface of a minimal entry
inside the diagram then becomes a surface with minimal seams between the copies, times the signs of
the relabellings at the states, and every surface with minimal seams there comes from such an entry.

## Main results

* `ClarkMorrisonWalker.exists_isMinimalSeamSurface`: from the diagrams to the copies;
* `ClarkMorrisonWalker.exists_of_isMinimalSeamSurface`: from the copies to the diagrams.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode CategoryTheory
open Canon.ClarkMorrisonWalker (EndPoint IsLocalSeams IsMinimalSeamSurface StateHom StateMark
  copyMark dottedMap pointEquiv stateHom)
open Canon.LinkHomology.MovieStep (disorientedRelabelEntry)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (φ : L.DartTransfer L')
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  {P Q : Canon.LinkDiagram} (M : (D.composite (withActive L T) J ν hJ).linkCode.Relabelling P)
  (N : (D.composite (withActive L' T) J' ν' hJ').linkCode.Relabelling Q)

/-- Relabellings of the codes before and after an interaction in a hole carry the outer points,
the crossings of the hole and those outside it to the given ones. -/
structure IsHoleCopy (e : Fin P.numCrossings → Fin Q.numCrossings) (K : Set (Fin P.numCrossings))
    (join : EndPoint P Q → EndPoint P Q → Prop) : Prop where
  join_iff : ∀ p q, join (Sum.map (pointEquiv M) (pointEquiv N) p)
    (Sum.map (pointEquiv M) (pointEquiv N) q) ↔ outerJoin D φ T J ν hJ J' ν' hJ' p q
  mem_iff : ∀ c, M.crossing c ∈ K ↔ c ∈ holeCrossings D T J ν hJ
  image_iff : ∀ c, N.crossing c ∈ e '' K ↔ c ∈ holeCrossings D T J' ν' hJ'
  outside_eq : ∀ j c, e (M.crossing (outsideIndex D T J ν hJ j c)) =
    N.crossing (outsideIndex D T J' ν' hJ' j c)

variable {D φ T J ν hJ J' ν' hJ' M N}
  {a : (D.composite (withActive L T) J ν hJ).State}
  {a' : (D.composite (withActive L' T) J' ν' hJ').State}

variable {e : Fin P.numCrossings → Fin Q.numCrossings} {K : Set (Fin P.numCrossings)}
  {join : EndPoint P Q → EndPoint P Q → Prop}
  {μ : CodeMark D T J ν hJ J' ν' hJ' a a' → CodeMark D T J ν hJ J' ν' hJ' a a'}
  (hG : IsHoleCopy D φ T J ν hJ J' ν' hJ' M N e K join)
  (hμ : Canon.ClarkMorrisonWalker.IsSeamPairing
    (S := Canon.ClarkMorrisonWalker.disorientedSmoothing
      (D.composite (withActive L T) J ν hJ).linkCode
      ((D.composite (withActive L T) J ν hJ).stateSet a))
    (T := Canon.ClarkMorrisonWalker.disorientedSmoothing
      (D.composite (withActive L' T) J' ν' hJ').linkCode
      ((D.composite (withActive L' T) J' ν' hJ').stateSet a')) μ)

include hG hμ

/-- **Minimal seams of the codes are local seams of the copies.** -/
theorem isLocalSeams_imageMark_iff {μ₁}
    (hm : ∀ z, μ₁ (imageMark M N a a' z) = imageMark M N a a' (μ z)) :
    IsLocalSeams (B := imageState M a) (C := imageState N a') e K join μ₁ ↔
      IsMinimalMate D φ T J ν hJ J' ν' hJ' μ := by
  let e₀ := fun c => N.crossing.symm (e (M.crossing c))
  have he : ∀ c, e (M.crossing c) = N.crossing (e₀ c) := fun c =>
    (N.crossing.apply_symm_apply _).symm
  have hout : ∀ j c, e₀ (outsideIndex D T J ν hJ j c) = outsideIndex D T J' ν' hJ' j c :=
    fun j c => N.crossing.symm_apply_eq.2 (hG.outside_eq j c)
  have himg : e₀ '' holeCrossings D T J ν hJ = holeCrossings D T J' ν' hJ' := Set.ext fun c =>
    (Canon.ClarkMorrisonWalker.mem_image_crossing_iff M N hG.mem_iff he c).symm.trans
      (hG.image_iff c)
  refine (Canon.ClarkMorrisonWalker.isLocalSeams_copy_iff M N
    (B := (D.composite (withActive L T) J ν hJ).stateSet a)
    (C := (D.composite (withActive L' T) J' ν' hJ').stateSet a')
    (fun _ => M.crossing.injective.mem_finset_image)
    (fun _ => N.crossing.injective.mem_finset_image) hG.join_iff hG.mem_iff he hm).trans ?_
  unfold IsLocalSeams
  rw [himg]
  constructor
  · rintro ⟨hv, hr, hl⟩
    have hbefore : ∀ n j c, n.1.1 = outsideIndex D T J ν hJ j c →
        ∃ n', μ (Sum.inl n) = Sum.inr n' ∧ n'.1.1 = outsideIndex D T J' ν' hJ' j c ∧
          n'.2 = n.2 := fun n j c hn => by
      obtain ⟨n', h₁, h₂, h₃⟩ := hv n (hn ▸ outsideIndex_notMem D T J ν hJ j c)
      exact ⟨n', h₁, h₂.trans ((congrArg e₀ hn).trans (hout j c)), h₃⟩
    refine ⟨hbefore, fun n j c hn => ?_, hl⟩
    obtain ⟨n₀, h₀⟩ := hr n (hn ▸ outsideIndex_notMem D T J' ν' hJ' j c)
    have hinv : μ (Sum.inl n₀) = Sum.inr n := (congrArg μ h₀).symm.trans (hμ.1 _)
    have hn₀ : n₀.1.1 ∉ holeCrossings D T J ν hJ := fun hh => by
      have h := (mem_holeCrossings_iff_of_eqvGen D T J ν hJ J' ν' hJ'
        (hl (Sum.inl n₀) hh)).1 hh
      rw [hinv] at h
      exact outsideIndex_notMem D T J' ν' hJ' j c (hn ▸ h)
    obtain ⟨j₀, c₀, hc₀⟩ := exists_outsideIndex D T J ν hJ hn₀
    obtain ⟨n', h₁, h₂, h₃⟩ := hbefore n₀ j₀ c₀ hc₀
    obtain rfl : n = n' := Sum.inr_injective (hinv.symm.trans h₁)
    obtain ⟨rfl, rfl⟩ := Sigma.mk.inj (outsideIndex_injective D T J' ν' hJ' (h₂.symm.trans hn))
    exact ⟨n₀, h₀, hc₀, h₃.symm⟩
  · intro h
    refine ⟨fun n hn => ?_, fun n hn => ?_, h.local_strands⟩
    · obtain ⟨j, c, hc⟩ := exists_outsideIndex D T J ν hJ hn
      obtain ⟨n', h₁, h₂, h₃⟩ := h.before n j c hc
      exact ⟨n', h₁, h₂.trans ((congrArg e₀ hc).trans (hout j c)).symm, h₃⟩
    · obtain ⟨j, c, hc⟩ := exists_outsideIndex D T J' ν' hJ' hn
      obtain ⟨n', h₁, -, -⟩ := h.after n j c hc
      exact ⟨n', h₁⟩

omit hG hμ

variable {mate : HoleMark L L' → HoleMark L L'}
  (hp : IsSeamPairing (Diagram.PD.stateMate
    (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))))

/-- The seams of an interaction are a pairing on the codes. -/
theorem isSeamPairing_actCodeMate
    (hp : IsSeamPairing (Diagram.PD.stateMate
      (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a')))) :
    Canon.ClarkMorrisonWalker.IsSeamPairing
      (S := Canon.ClarkMorrisonWalker.disorientedSmoothing
        (D.composite (withActive L T) J ν hJ).linkCode
        ((D.composite (withActive L T) J ν hJ).stateSet a))
      (T := Canon.ClarkMorrisonWalker.disorientedSmoothing
        (D.composite (withActive L' T) J' ν' hJ').linkCode
        ((D.composite (withActive L' T) J' ν' hJ').stateSet a'))
      (codeMate D T J ν hJ J' ν' hJ' a a' mate) :=
  Diagram.PD.isSeamPairing_codeMate
    ((D.composite (withActive L T) J ν hJ).toCode.1.mem_stateFinset a)
    ((D.composite (withActive L' T) J' ν' hJ').toCode.1.mem_stateFinset a') hp

include φ in
/-- The surface of an interaction without joins of its own, on the codes. -/
theorem isHomeomorphic_toOther_actSurface (h0 : L.arcs.loops = 0) :
    ((Diagram.PD.stateSurface hp (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).toOther.relabel
      ((D.composite (withActive L T) J ν hJ).toCode.1.codeRelabelling _
        ((D.composite (withActive L T) J ν hJ).toCode.1.mem_stateFinset a))
      ((D.composite (withActive L' T) J' ν' hJ').toCode.1.codeRelabelling _
        ((D.composite (withActive L' T) J' ν' hJ').toCode.1.mem_stateFinset a'))).IsHomeomorphic
      (Canon.ClarkMorrisonWalker.stateSurface (isSeamPairing_actCodeMate hp)
        (outerJoin D φ T J ν hJ J' ν' hJ')) :=
  (congrArg _ (stateSurface_actJoin D φ T J ν hJ J' ν' hJ' h0
    (isSeamPairing_actCodeMate hp))).mp
    (Diagram.PD.toOther_stateSurface_isHomeomorphic
      ((D.composite (withActive L T) J ν hJ).toCode.1.mem_stateFinset a)
      ((D.composite (withActive L' T) J' ν' hJ').toCode.1.mem_stateFinset a')
      (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False) hp)

variable {μ₁ : StateMark P (imageState M a) ⊕ StateMark Q (imageState N a') →
    StateMark P (imageState M a) ⊕ StateMark Q (imageState N a')}
  (hm₁ : Canon.ClarkMorrisonWalker.IsSeamPairing
    (S := Canon.ClarkMorrisonWalker.disorientedSmoothing P (imageState M a))
    (T := Canon.ClarkMorrisonWalker.disorientedSmoothing Q (imageState N a')) μ₁)
  (hm : ∀ z, μ₁ (imageMark M N a a' z) =
    imageMark M N a a' (codeMate D T J ν hJ J' ν' hJ' a a' mate z))

include hG hm

/-- **The surface of an interaction without joins of its own, on the copies**: the surface with
the seams and the joins carried along, times the signs. -/
theorem relabelledHom_ofSurface (h0 : L.arcs.loops = 0) {R : Type} [CommRing R] {ω : Rˣ} (k : R) :
    relabelledHom R ω M N a a'
        (k • DisCob.ofSurface (Diagram.PD.stateSurface hp
          (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False))) =
      dottedMap (((copySign M N a a' : R) * k) •
        stateHom R ω hm₁ join) :=
  relabelledHom_surface (isHomeomorphic_toOther_actSurface (φ := φ) hp h0) hm₁ hm hG.join_iff k

/-- The copy has the Euler characteristic of the surface inside the diagram. -/
theorem eulerChar_actSurface (h0 : L.arcs.loops = 0) :
    (Diagram.PD.stateSurface hp (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar =
      (Canon.ClarkMorrisonWalker.stateSurface hm₁ join).eulerChar :=
  eulerChar_surface (isHomeomorphic_toOther_actSurface (φ := φ) hp h0) hm₁ hm hG.join_iff

omit hm hG

/-- Agreement outside the hole, in both forms. -/
theorem agreesOutside_iff_agreeOutside :
    AgreesOutside L L' T a a' ↔ D.AgreeOutside T J ν hJ J' ν' hJ' a a' :=
  ⟨fun h => (agreeOutside_iff_forall D T J ν hJ J' ν' hJ' a a').2 fun j c => h ⟨j, c⟩,
    fun h y => (agreeOutside_iff_forall D T J ν hJ J' ν' hJ' a a').1 h y.1 y.2⟩

include hG hp in
/-- **A minimal surface inside the diagram is one between the copies**, times the signs. -/
theorem exists_isMinimalSeamSurface (h0 : L.arcs.loops = 0)
    (hend : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x)
    (hout : AgreesOutside L L' T a a')
    (hs : StaysOnStrands L L' (holeState L T a) (holeState L' T a') mate)
    (he : (Diagram.PD.stateSurface hp
      (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar = 0) :
    ∃ f, IsMinimalSeamSurface e K join (imageState M a) (imageState N a') f ∧
      ∀ {R : Type} [CommRing R] {ω : Rˣ} (k : R), ∃ hf, relabelledHom R ω M N a a'
          (k • DisCob.ofSurface (Diagram.PD.stateSurface hp
            (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False))) =
        dottedMap (((copySign M N a a' : R) * k) •
          (Canon.ClarkMorrisonWalker.UndottedDisorientedCob.ofSurface f hf :
            StateHom R ω (imageState M a) (imageState N a'))) := by
  have hcode := isSeamPairing_actCodeMate hp
  let z := imageMark M N a a'
  have hm : ∀ x, z (codeMate D T J ν hJ J' ν' hJ' a a' mate (z.symm (z x))) =
      z (codeMate D T J ν hJ J' ν' hJ' a a' mate x) := fun x => by rw [z.symm_apply_apply]
  have hm₁ : Canon.ClarkMorrisonWalker.IsSeamPairing
      (S := Canon.ClarkMorrisonWalker.disorientedSmoothing P (imageState M a))
      (T := Canon.ClarkMorrisonWalker.disorientedSmoothing Q (imageState N a'))
      (fun x => z (codeMate D T J ν hJ J' ν' hJ' a a' mate (z.symm x))) :=
    hcode.conj (S' := Canon.ClarkMorrisonWalker.disorientedSmoothing P (imageState M a))
      (T' := Canon.ClarkMorrisonWalker.disorientedSmoothing Q (imageState N a')) z
      (by rintro (n | n) <;> rfl) hm
  refine ⟨_, Canon.ClarkMorrisonWalker.isMinimalSeamSurface_iff.2 ⟨_, hm₁,
    (isLocalSeams_imageMark_iff hG hcode hm).2 (minimalSeams_codeMate D φ T J ν hJ J' ν' hJ'
      hend (agreesOutside_iff_agreeOutside.1 hout) hs), rfl,
    (eulerChar_actSurface hG hp hm₁ hm h0).symm.trans he⟩,
    fun k => ⟨_, relabelledHom_ofSurface hG hp hm₁ hm h0 k⟩⟩

omit hp

include hG in
/-- **The seams of a minimal surface between the copies** come from seams in the hole. -/
theorem exists_mate_of_isMinimalSeamSurface
    (hend : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x)
    (hout : AgreesOutside L L' T a a')
    {f : Canon.ClarkMorrisonWalker.DisorientedSurface
      (Canon.ClarkMorrisonWalker.disorientedSmoothing P (imageState M a))
      (Canon.ClarkMorrisonWalker.disorientedSmoothing Q (imageState N a'))}
    (hf : IsMinimalSeamSurface e K join (imageState M a) (imageState N a') f) :
    ∃ mate, StaysOnStrands L L' (holeState L T a) (holeState L' T a') mate ∧
      ∃ (_ : IsSeamPairing (Diagram.PD.stateMate
          (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))))
        (μ₁ : StateMark P (imageState M a) ⊕ StateMark Q (imageState N a') →
          StateMark P (imageState M a) ⊕ StateMark Q (imageState N a'))
        (hm₁ : Canon.ClarkMorrisonWalker.IsSeamPairing
          (S := Canon.ClarkMorrisonWalker.disorientedSmoothing P (imageState M a))
          (T := Canon.ClarkMorrisonWalker.disorientedSmoothing Q (imageState N a')) μ₁),
      (Canon.ClarkMorrisonWalker.stateSurface hm₁ join).eulerChar = 0 ∧
      f = Canon.ClarkMorrisonWalker.stateSurface hm₁ join ∧
      ∀ z, μ₁ (imageMark M N a a' z) =
        imageMark M N a a' (codeMate D T J ν hJ J' ν' hJ' a a' mate z) := by
  obtain ⟨μ₁, hm₁, hl, rfl, he⟩ := Canon.ClarkMorrisonWalker.isMinimalSeamSurface_iff.1 hf
  let z := imageMark M N a a'
  let μ := fun x => z.symm (μ₁ (z x))
  have hμ : Canon.ClarkMorrisonWalker.IsSeamPairing
      (S := Canon.ClarkMorrisonWalker.disorientedSmoothing
        (D.composite (withActive L T) J ν hJ).linkCode
        ((D.composite (withActive L T) J ν hJ).stateSet a))
      (T := Canon.ClarkMorrisonWalker.disorientedSmoothing
        (D.composite (withActive L' T) J' ν' hJ').linkCode
        ((D.composite (withActive L' T) J' ν' hJ').stateSet a')) μ :=
    hm₁.conj (S' := Canon.ClarkMorrisonWalker.disorientedSmoothing
        (D.composite (withActive L T) J ν hJ).linkCode
        ((D.composite (withActive L T) J ν hJ).stateSet a))
      (T' := Canon.ClarkMorrisonWalker.disorientedSmoothing
        (D.composite (withActive L' T) J' ν' hJ').linkCode
        ((D.composite (withActive L' T) J' ν' hJ').stateSet a')) z.symm
      (fun x => by
        obtain ⟨x, rfl⟩ := z.surjective x
        refine (congrArg _ (z.symm_apply_apply x)).trans ?_
        rcases x with n | n <;> rfl)
      (fun x => congrArg (fun w => z.symm (μ₁ w)) (z.apply_symm_apply x))
  have hm : ∀ x, μ₁ (z x) = z (μ x) := fun x => (z.apply_symm_apply _).symm
  obtain ⟨mate, hs, hmate⟩ := exists_staysOnStrands D T J ν hJ J' ν' hJ' hend
    (agreesOutside_iff_agreeOutside.1 hout) ((isLocalSeams_imageMark_iff hG hμ hm).1 hl)
  rw [← hmate] at hμ hm
  have hp := Diagram.PD.isSeamPairing_of_codeMate
    ((D.composite (withActive L T) J ν hJ).toCode.1.mem_stateFinset a)
    ((D.composite (withActive L' T) J' ν' hJ').toCode.1.mem_stateFinset a')
    (mate := actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a')) hμ
  exact ⟨mate, hs, hp, μ₁, hm₁, he, rfl, hm⟩

include hG in
/-- **A minimal surface between the copies is that of one inside the diagram**, times the signs. -/
theorem exists_of_isMinimalSeamSurface (h0 : L.arcs.loops = 0)
    (hend : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x)
    (hout : AgreesOutside L L' T a a')
    {f : Canon.ClarkMorrisonWalker.DisorientedSurface
      (Canon.ClarkMorrisonWalker.disorientedSmoothing P (imageState M a))
      (Canon.ClarkMorrisonWalker.disorientedSmoothing Q (imageState N a'))}
    (hf : IsMinimalSeamSurface e K join (imageState M a) (imageState N a') f) :
    ∃ mate, StaysOnStrands L L' (holeState L T a) (holeState L' T a') mate ∧
      ∃ hp : IsSeamPairing (Diagram.PD.stateMate
        (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))),
      (Diagram.PD.stateSurface hp
        (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar = 0 ∧
      ∀ {R : Type} [CommRing R] {ω : Rˣ} (k : R) hu, relabelledHom R ω M N a a'
          (k • DisCob.ofSurface (Diagram.PD.stateSurface hp
            (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False))) =
        dottedMap (((copySign M N a a' : R) * k) •
          (Canon.ClarkMorrisonWalker.UndottedDisorientedCob.ofSurface f hu :
            StateHom R ω (imageState M a) (imageState N a'))) := by
  obtain ⟨mate, hs, hp, μ₁, hm₁, he, rfl, hm⟩ :=
    exists_mate_of_isMinimalSeamSurface hG hend hout hf
  exact ⟨mate, hs, hp, (eulerChar_actSurface hG hp hm₁ hm h0).trans he,
    fun k _ => relabelledHom_ofSurface hG hp hm₁ hm h0 k⟩

end ClarkMorrisonWalker

end

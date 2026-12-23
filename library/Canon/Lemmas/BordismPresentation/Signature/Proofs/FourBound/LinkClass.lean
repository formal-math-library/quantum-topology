/-
Classes of the traces of surgery presentations of the three-sphere.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleUnion
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.TraceNearness
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.TwistedGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgeryCombine
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingChain
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPreimage
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingUnique

/-!
# Fillings by the traces of framed links with surgery the sphere

Links related by Fenn–Rourke moves have near traces, modulo any group which contains the twist
classes and the differences of the traces of the unit circle with framing `±1` and the ball.  As
every surgery presentation of the sphere is related to the empty link, the difference of its trace
and the ball lies in such a group.

## Main results

* `BordismPresentation.Signature.TracesNear`, with `symm`, `trans`.
* `BordismPresentation.Signature.tracesNear_of_isFennRourkeEquivalent`.
* `BordismPresentation.Signature.isNear_traceFilling_ball_of_isEmpty`: an empty link.
* `BordismPresentation.Signature.delta_traceFilling_map_mem_of_hasTubeFramings`.
-/

open scoped Manifold ContDiff
open Set Function Canon Canon.CircleSurgery Canon.Link.IsOpenTubeFamily
open BordismPresentation.Signature.Filling

noncomputable section

namespace BordismPresentation.Signature

/-- `A` is the filling by the trace of some surgery along tubes with the framings of `L`. -/
def IsTraceOf (L : SpatialFramedLink) {N : BordismB.ClosedOrientedManifold 3} (A : Filling N) :
    Prop :=
  ∃ (T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (σ : Fin L.numComponents → Circle × ℂ → N.carrier) (ψ : SphereThree → N.carrier)
    (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
      N.toOther.orientation (sphereTube T) σ ψ),
    L.toLink.HasTubeFramings T L.framingNumber ∧ A = traceFilling g

/-- Any trace of the first link is near any trace of the second. -/
def TracesNear (S : AddSubgroup (BordismB.BordismGroup 4)) (L L' : SpatialFramedLink) : Prop :=
  ∀ (N N' : BordismB.ClosedOrientedManifold 3) [Nonempty N.carrier] [Nonempty N'.carrier]
    (A : Filling N) (B : Filling N'), IsTraceOf L A → IsTraceOf L' B → IsNear S A B

/-- Every framed link has a trace. -/
theorem exists_isTraceOf (L : SpatialFramedLink) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (_ : Nonempty N.carrier) (A : Filling N),
      IsTraceOf L A := by
  obtain ⟨τ, hτ⟩ := L.exists_hasTubeFramings
  obtain ⟨X, ψ, σ, g⟩ := hτ.1.exists_isSurgeryGluing
  obtain ⟨T, σ', hT, g', hl⟩ := g.exists_oriented hτ
  have gf := g'.isFramedSurgeryGluing hl
  rw [← orientation_toOther_sphere] at gf
  exact ⟨BordismB.ClosedOrientedManifold.ofOther X, ⟨ψ SphereThree.northPole⟩, _,
    T, _, ψ, gf, hT, rfl⟩

variable {S : AddSubgroup (BordismB.BordismGroup 4)} {L L' L'' : SpatialFramedLink}

/-- Nearness of traces is symmetric. -/
theorem TracesNear.symm (h : TracesNear S L L') : TracesNear S L' L :=
  fun N N' _ _ A B hA hB => (h N' N B A hB hA).symm

/-- Nearness of traces is transitive. -/
theorem TracesNear.trans (h : TracesNear S L L') (h' : TracesNear S L' L'') :
    TracesNear S L L'' := fun N N' _ _ A B hA hB => by
  obtain ⟨M, _, C, hC⟩ := exists_isTraceOf L'
  exact (h N M A C hA hC).trans (h' M N' C B hC hB)

/-- Isotopic framed links have near traces. -/
theorem tracesNear_of_isIsotopicUnoriented (hS : twistClasses ≤ S)
    (h : L.IsIsotopicUnoriented L') : TracesNear S L L' := by
  rintro N N' _ _ _ _ ⟨T, σ, ψ, g, hT, rfl⟩ ⟨T', σ', ψ', g', hT', rfl⟩
  exact isNear_traceFilling_of_isIsotopicUnoriented hS h hT hT' g g'

/-- The traces of a combined surgery and of its second step differ by the first trace and the
ball. -/
theorem delta_traceFilling_combine {N N' : BordismB.ClosedOrientedManifold 3}
    [Nonempty N.carrier] [Nonempty N'.carrier] {ι κ ι' : Type}
    {τ : ι → Circle × ℂ → (BordismB.ClosedOrientedManifold.sphere 3).carrier}
    {σ : ι → Circle × ℂ → N.carrier}
    {τ' : κ → Circle × ℂ → (BordismB.ClosedOrientedManifold.sphere 3).carrier}
    {σ₂ : κ → Circle × ℂ → N'.carrier}
    {ψ : (BordismB.ClosedOrientedManifold.sphere 3).carrier → N.carrier}
    {φ : N.carrier → N'.carrier}
    {τ₂ : κ → Circle × ℂ → N.carrier}
    (g₁ : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
      N.toOther.orientation τ σ ψ)
    (g₂ : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ₂ σ₂ φ)
    (hτ₂ : ∀ b, ψ ∘ τ' b = τ₂ b)
    {T : ι' → Circle × ℂ → (BordismB.ClosedOrientedManifold.sphere 3).carrier}
    {σT : ι' → Circle × ℂ → N'.carrier}
    (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
      N'.toOther.orientation T σT (φ ∘ ψ))
    (e : ι ⊕ κ ≃ ι') (hl : ∀ a, T (e (.inl a)) = τ a) (hr : ∀ b, T (e (.inr b)) = τ' b)
    (hσl : ∀ a, σT (e (.inl a)) = φ ∘ σ a) (hσr : ∀ b, σT (e (.inr b)) = σ₂ b) :
    (traceFilling g).delta ((traceFilling g₁).extend (handleCobordism g₂)) = 0 := by
  obtain rfl : (fun b => ψ ∘ τ' b) = τ₂ := funext hτ₂
  have g₁₂ : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
      N'.toOther.orientation (Sum.elim τ τ') (Sum.elim (fun a => φ ∘ σ a) σ₂) (φ ∘ ψ) := by
    have h := g.reindex e
    rw [show T ∘ e = Sum.elim τ τ' from funext (Sum.rec hl hr),
      show σT ∘ e = Sum.elim (fun a => φ ∘ σ a) σ₂ from funext (Sum.rec hσl hσr)] at h
    exact h
  obtain ⟨F⟩ := (isHandleModel_handleCobordism g₁).nonempty_iso_extend_extend
    (isHandleModel_handleCobordism g₂) (isHandleModel_handleCobordism g₁₂)
    (fun _ => rfl) (fun _ _ => rfl) ball
  obtain ⟨G⟩ := nonempty_iso_handleCobordism ball g₁₂ g (Diffeomorph.refl (𝓡 3) _ ∞)
    (Manifold.Orientation.Preserves.id _) (Diffeomorph.refl (𝓡 3) _ ∞)
    (Manifold.Orientation.Preserves.id _) e (fun _ => false) (fun _ => false)
    (fun x q => by cases x <;> simp [hl, hr, circleFlip, Link.discFlip])
    fun _ _ => rfl
  have h₂ : ((ball.map (Diffeomorph.refl (𝓡 3) _ ∞) (Manifold.Orientation.Preserves.id _)).extend
      (handleCobordism g)).delta ((ball.extend (handleCobordism g₁)).extend (handleCobordism g₂)) =
        0 :=
    (delta_congr_left G _).trans ((delta_congr_left (mapReflIso _) _).trans
      ((delta_congr_left F _).trans (delta_self _)))
  have h₁ : (ball.extend (handleCobordism g)).delta ((ball.map (Diffeomorph.refl (𝓡 3) _ ∞)
      (Manifold.Orientation.Preserves.id _)).extend (handleCobordism g)) = 0 :=
    (delta_extend _ _ _).trans ((delta_congr_right _ (mapReflIso ball)).trans (delta_self _))
  exact (delta_add _ _ _).symm.trans ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0))

/-- **A Fenn–Rourke move in standard position keeps traces near.** -/
theorem tracesNear_of_isUnitCircleSurgery (hS : twistClasses ≤ S)
    (hU : ∀ (b : Bool) (C : Fin (Link.unlink 1).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (σ : Fin (Link.unlink 1).numComponents → Circle × ℂ → SphereThree)
      (p : SphereThree → SphereThree)
      (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
        (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation (sphereTube C) σ p),
      (Link.unlink 1).HasTubeFramings C (fun _ => twistFraming b) →
        (traceFilling g).delta ball ∈ S)
    {A B : SpatialFramedLink} (h : A.IsUnitCircleSurgery B) : TracesNear S A B := by
  obtain ⟨A₀, b, X, e, C, σC, p, T, τ, ψ, σ, σA, hA, hC, gC, hτ, gB, hT, gA, hl, hr, hσl, hσr⟩ :=
    exists_twisted_gluing h
  rw [← orientation_toOther_sphere] at gC gB gA
  intro N N' _ _ a b' ha hb
  have : Nonempty X.carrier := ⟨ψ SphereThree.northPole⟩
  have haA : IsNear S a (traceFilling (M := BordismB.ClosedOrientedManifold.ofOther X) gA) :=
    tracesNear_of_isIsotopicUnoriented hS hA _ _ a _ ha ⟨T, σA, _, gA, hT, rfl⟩
  have hBb : IsNear S (traceFilling (M := BordismB.ClosedOrientedManifold.ofOther X) gB) b' :=
    tracesNear_of_isIsotopicUnoriented hS (SpatialFramedLink.isIsotopicUnoriented_refl B) _ _ _ b'
      ⟨τ, σ, _, gB, hτ, rfl⟩ hb
  refine haA.trans (IsNear.trans (.of_delta_mem ?_) hBb)
  have h₀ : (traceFilling (M := BordismB.ClosedOrientedManifold.ofOther X) gA).delta
      ((traceFilling gC).extend (handleCobordism gB)) = 0 :=
    delta_traceFilling_combine gC gB (τ' := fun k => sphereTube T (e (.inr k))) hr gA e hl
      (fun _ => rfl) hσl hσr
  have h₁ : ((traceFilling gC).extend (handleCobordism gB)).delta
      (traceFilling (M := BordismB.ClosedOrientedManifold.ofOther X) gB) =
        (traceFilling gC).delta ball := delta_extend _ _ _

  rw [← delta_add _ ((traceFilling gC).extend (handleCobordism gB)), h₀, h₁, zero_add]
  exact hU b C σC p gC hC

/-- **Fenn–Rourke equivalent links have near traces.** -/
theorem tracesNear_of_isFennRourkeEquivalent (hS : twistClasses ≤ S)
    (hU : ∀ (b : Bool) (C : Fin (Link.unlink 1).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (σ : Fin (Link.unlink 1).numComponents → Circle × ℂ → SphereThree)
      (p : SphereThree → SphereThree)
      (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
        (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation (sphereTube C) σ p),
      (Link.unlink 1).HasTubeFramings C (fun _ => twistFraming b) →
        (traceFilling g).delta ball ∈ S)
    (h : L.IsFennRourkeEquivalent L') : TracesNear S L L' := by
  have key : ∀ {A B : SpatialFramedLink}, A.IsUnknotSurgery B → TracesNear S A B :=
    fun ⟨A', B', hA, hAB, hB⟩ => ((tracesNear_of_isIsotopicUnoriented hS hA).trans
      (tracesNear_of_isUnitCircleSurgery hS hU hAB)).trans
        (tracesNear_of_isIsotopicUnoriented hS hB)
  induction h with
  | rel A B hAB =>
    rcases hAB with hAB | hAB | hAB
    exacts [tracesNear_of_isIsotopicUnoriented hS hAB, key hAB, (key hAB).symm]
  | refl A =>
    exact tracesNear_of_isIsotopicUnoriented hS (SpatialFramedLink.isIsotopicUnoriented_refl A)
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Surgery along no tubes is the identity. -/
private theorem isFramedSurgeryGluing_id {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {κ : Type*} [IsEmpty κ] (τ σ : κ → Circle × ℂ → M) :
    IsFramedSurgeryGluing o o τ σ id where
  link := ⟨isEmptyElim, fun a => isEmptyElim a, inferInstance⟩
  newTube_isOpenEmbedding := isEmptyElim
  newTube_isLocalDiffeomorph := isEmptyElim
  newTube_disjoint a := isEmptyElim a
  contMDiffOn := contMDiffOn_id
  injOn := injective_id.injOn
  image_compl := by simp
  orientation p _ := preservesOrientationAt_id p
  gluing := isEmptyElim

/-- The trace of the empty link is near the ball. -/
theorem isNear_traceFilling_ball_of_isEmpty {N : BordismB.ClosedOrientedManifold 3}
    [Nonempty N.carrier] {ι : Type} [IsEmpty ι]
    {τ : ι → Circle × ℂ → (BordismB.ClosedOrientedManifold.sphere 3).carrier}
    {σ : ι → Circle × ℂ → N.carrier}
    {ψ : (BordismB.ClosedOrientedManifold.sphere 3).carrier → N.carrier}
    (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
      N.toOther.orientation τ σ ψ) :
    IsNear S (traceFilling g) ball := by
  have g₀ : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
      (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation τ τ id :=
    isFramedSurgeryGluing_id τ τ
  have h₀ : (traceFilling g₀).delta ball = 0 := by
    have g₂ : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
        (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
            (τ ∘ (isEmptyElim : Empty → ι))
        (τ ∘ (isEmptyElim : Empty → ι)) id :=
      isFramedSurgeryGluing_id _ _
    have e := delta_traceFilling_combine g₀ g₂ (τ' := τ ∘ (isEmptyElim : Empty → ι))
      (fun b => b.elim) g₀ (Equiv.sumEmpty ι Empty) isEmptyElim (fun b => b.elim) isEmptyElim
      (fun b => b.elim)
    have e' : (traceFilling g₀).delta (ball.extend (handleCobordism g₂)) = 0 := by
      obtain ⟨G⟩ := nonempty_iso_handleCobordism ball g₂ g₀ (Diffeomorph.refl (𝓡 3) _ ∞)
        (Manifold.Orientation.Preserves.id _) (Diffeomorph.refl (𝓡 3) _ ∞)
        (Manifold.Orientation.Preserves.id _) (Equiv.equivOfIsEmpty Empty ι)
        (fun _ => false) (fun _ => false) (fun b => b.elim)
        fun _ _ => rfl
      rw [traceFilling, ← delta_congr_right _ (mapReflIso (ball.extend (handleCobordism g₂))),
        ← delta_congr_right _ G, delta_extend, delta_congr_right _ (mapReflIso ball), delta_self]
    rw [← delta_add _ (ball.extend (handleCobordism g₂)), e', zero_add, delta_symm, delta_extend,
      neg_eq_zero] at e
    exact e
  obtain ⟨f, hf, hfψ⟩ := g₀.exists_diffeomorph g
  have hf' : (BordismB.ClosedOrientedManifold.sphere 3).orientation.Preserves N.orientation f :=
    (Manifold.Orientation.preserves_toOther_iff _ _ f).1 hf
  obtain ⟨F⟩ := nonempty_iso_handleCobordism ball g₀ g (Diffeomorph.refl (𝓡 3) _ ∞)
    (Manifold.Orientation.Preserves.id _) f hf' (Equiv.refl ι) (fun _ => false)
    (fun _ => false) isEmptyElim fun p hp => hfψ p hp
  have h₁ : IsNear S (traceFilling g) ((ball.map (Diffeomorph.refl (𝓡 3) _ ∞)
      (Manifold.Orientation.Preserves.id _)).extend (handleCobordism g)) := by
    refine .of_delta_mem ?_
    rw [traceFilling, delta_extend, delta_congr_right _ (mapReflIso ball), delta_self]
    exact S.zero_mem
  exact ((h₁.trans (.of_iso S F)).trans (IsNear.of_map S (traceFilling g₀) f hf').symm).trans
    (.of_delta_mem (h₀.symm ▸ S.zero_mem))

/-- **The trace of a surgery presentation of the sphere differs from the ball by a class in
`S`**, after any identification of the result with the sphere. -/
theorem delta_traceFilling_map_mem_of_hasTubeFramings (hS : twistClasses ≤ S)
    (hU : ∀ (b : Bool) (C : Fin (Link.unlink 1).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (σ : Fin (Link.unlink 1).numComponents → Circle × ℂ → SphereThree)
      (p : SphereThree → SphereThree)
      (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
        (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation (sphereTube C) σ p),
      (Link.unlink 1).HasTubeFramings C (fun _ => twistFraming b) →
        (traceFilling g).delta ball ∈ S)
    {N : BordismB.ClosedOrientedManifold 3} [Nonempty N.carrier]
    {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hT : L.toLink.HasTubeFramings T L.framingNumber)
    {σ : Fin L.numComponents → Circle × ℂ → N.carrier} {ψ : SphereThree → N.carrier}
    (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
      N.toOther.orientation (sphereTube T) σ ψ)
    (e : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (BordismB.ClosedOrientedManifold.sphere 3).carrier)
    (he : N.orientation.Preserves (BordismB.ClosedOrientedManifold.sphere 3).orientation e) :
    ((traceFilling g).map e he).delta ball ∈ S := by
  have he' : IsOrientationPreserving N.toOther.orientation (ManifoldOrientation.sphere 3) e :=
    orientation_toOther_sphere ▸ (Manifold.Orientation.preserves_toOther_iff _ _ _).2 he
  have hp : L.IsSurgeryPresentation (ManifoldOrientation.sphere 3) :=
    SpatialFramedLink.IsGluedBy.isSurgeryPresentation (ψ := e ∘ ψ) ⟨T, _, hT,
      (hT.1.isSurgeryGluing_of_isFramedSurgeryGluing
        (orientation_toOther_sphere ▸ g)).comp_diffeomorph e he'⟩
  obtain ⟨M, _, C, hC⟩ := exists_isTraceOf (SpatialFramedLink.flatUnlink 0)
  have h₁ : IsNear S (traceFilling g) C :=
    tracesNear_of_isFennRourkeEquivalent hS hU
      (SpatialFramedLink.IsKirbyEquivalent.isFennRourkeEquivalent
        hp.isKirbyEquivalent_flatUnlink_zero) N M _ C ⟨T, σ, ψ, g, hT, rfl⟩ hC
  obtain ⟨T₀, σ₀, ψ₀, g₀, -, rfl⟩ := hC
  have : IsEmpty (Fin (SpatialFramedLink.flatUnlink 0).numComponents) := Fin.isEmpty'
  exact (h₁.trans (isNear_traceFilling_ball_of_isEmpty g₀)).delta_map_mem ball (fun φ hφ => by
    rw [delta_symm]
    exact S.neg_mem (hS (delta_map_mem_twistClasses φ hφ))) e he

end BordismPresentation.Signature

end

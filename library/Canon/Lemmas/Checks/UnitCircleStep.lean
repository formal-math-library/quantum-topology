/-
Kirby's first move on surgery presentations of the 3-sphere.
-/
import Canon.Export.CGP.SpherePresentation
import Canon.Kirby.BlowUp
import Canon.Kirby.FennRourke
import Canon.Lemmas.Export.CGP.SphereGluing.Moves
import Canon.Lemmas.Kirby.TwistLinking
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Adding and removing a circle on a presented sphere

Kirby's first move inserts or eliminates an unknotted component with framing `±1` unlinked from the
others (`Kirby.IsStabilization`).  On surgery presentations of the 3-sphere the library has the step
`Export.SpherePresentation.IsUnitCircleStep`, in which strands may run through the circle and the
identification of the result of surgery with the sphere is carried along.  The first is the second
with no strand through the circle: whatever the identification, the move on the framed link is the
step on the presentations, up to isotopies.

## Main results

* `Checks.UnitCircle.exists_isFennRourkeBlowDown`: on framed links.
* `Checks.UnitCircle.exists_isUnitCircleStep`: on presentations of the sphere.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Checks.UnitCircle

open Export Knot

variable {m n : ℕ}

/-- Isotopic links with the same framings are isotopic as framed links. -/
theorem isotopicB_of_isotopicB
    {L L' : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.toLink.IsotopicB L'.toLink) (hf : L'.framing = L.framing) : L.IsotopicB L' := by
  refine ⟨Equiv.refl _, fun _ => false, ?_, fun j => by rw [hf]; rfl⟩
  have h0 : (L.toLink.sublink (Equiv.refl (Fin n)).toEmbedding).reorient (fun _ => false) =
      L.toLink := by
    ext i t
    rfl
  rw [h0]
  exact h

/-- **An inserted circle can be twisted away.** If `L'` is the framed link `L` with an unknotted,
unlinked component of framing `±1` inserted, then surgery on this component turns `L'` into `L`, up
to an isotopy of links which keeps the framings. -/
theorem exists_isFennRourkeBlowDown
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Kirby.IsBlowUp L L') :
    ∃ N : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m,
      Kirby.IsFennRourkeBlowDown L' ⟨N, L.framing⟩ ∧ N.IsotopicB L.toLink := by
  obtain ⟨k, ι, hrange, hsub, hfr, hε, d, hd, hinj, himm, hdk, hmiss⟩ := h
  have hι : ∀ i, ι i ≠ k := fun i hi => by
    have h1 : ι i ∈ range ι := ⟨i, rfl⟩
    rw [hrange] at h1
    exact h1 hi
  obtain ⟨K, N, hK, hKk, hN, hNiso⟩ := Kirby.exists_isotopic_fullTwist_of_disc L'.toLink k hd hinj
    himm hdk hmiss ι hι (-L'.framing k)
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  refine ⟨N, ⟨k, ι, ψ 1, hrange, hε,
    Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1, fun t => ?_,
    fun i => ⟨fun t => ?_, ?_⟩⟩, hsub ▸ hNiso⟩
  · rw [hψ1]
    exact hKk t
  · rw [hψ1]
    exact hN i t
  · show L.framing i = L'.framing (ι i) - L'.framing k * L'.toLink.sphereLinkingNumber (ι i) k ^ 2
    rw [L'.toLink.sphereLinkingNumber_eq_zero_of_disc (ι i) k hd hdk
      fun w hw ⟨t, ht⟩ => hmiss (ι i) (hι i) t ⟨w, hw, ht.symm⟩, hfr i]
    ring

/-- A diffeomorphism isotopic to the identity which carries the components of a framed link to those
of another one and the identification of the sphere to the other one is an isotopy step. -/
theorem isIsotopyStep_of_diffeomorph (A B : SpherePresentation)
    (e : Fin B.components ≃ Fin A.components) (ε : Fin B.components → Bool)
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hΦ : Manifold.IsSmoothlyIsotopicRefl Φ)
    (h : ∀ i t, Φ (A.link.toLink (e i) (Link.flip (ε i) t)) = B.link.toLink i t)
    (hf : ∀ i, B.link.framing i = A.link.framing (e i)) (hg : ∀ y, B.glue (Φ y) = A.glue y) :
    A.IsIsotopyStep B := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := hΦ.exists_family
  refine ⟨Ψ, e, hΨ, hΨ0, fun i => ?_, hf, fun x _ => (congrArg B.glue (hΨ1 x)).trans (hg x)⟩
  rw [show (Ψ 1 : _ → _) = Φ from funext hΨ1, ← range_comp]
  refine (Function.Surjective.range_comp (f := Link.flip (ε i)) (fun t => ?_) _).symm.trans
    (congrArg range (funext fun t => h i t))
  exact ⟨Link.flip (ε i) t, Link.flip_flip _ _⟩

/-- **Kirby's first move on presentations of the sphere.** Let the framed link of a surgery
presentation `A` of the 3-sphere be related to the framed link `L` by Kirby's first move. After an
isotopy compatible with the identifications `A` is related by a unit-circle step to a presentation
whose framed link is isotopic to `L`. -/
theorem exists_isUnitCircleStep (A : SpherePresentation)
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Kirby.IsStabilization A.link L) :
    ∃ A' B : SpherePresentation, A.IsIsotopyStep A' ∧ A'.IsUnitCircleStep B ∧
      B.link.IsotopicB L := by
  obtain ⟨T, hf, hg⟩ := A.exists_isSurgeryAlong
  rcases h with h | h
  · -- the insertion of a circle
    obtain ⟨N, ⟨k, ι, ψ, hι, hk, hψ, hψk, hb⟩, hN⟩ := exists_isFennRourkeBlowDown h
    obtain ⟨e, ε, Φ, hΦ, hΦA, hfr, T', hf', hg'⟩ := SphereGluing.exists_isSurgeryMap_of_isotopicB
      (isotopicB_of_isotopicB (L := A.link) (L' := ⟨N, A.link.framing⟩) hN.symm rfl) hf hg
    obtain ⟨T'', hf'', hg''⟩ := SphereGluing.exists_isSurgeryMap_blowUp hι hk hψ hψk hb hf' hg'
    let A' : SpherePresentation := ⟨_, _, _, T', hf', hg'⟩
    let B : SpherePresentation := ⟨_, _, _, T'', hf'', hg''⟩
    refine ⟨A', B, isIsotopyStep_of_diffeomorph A A' e ε hΦ hΦA hfr fun y =>
      congrArg A.glue (Φ.symm_apply_apply y), Or.inr ⟨k, ι, ψ, hι, hk, hψ, hψk, hb,
        fun x _ y hy => ?_⟩, isotopicB_of_isotopicB (Link.IsotopicB.refl _) rfl⟩
    rw [show y = Kirby.fullTwistSphere (-L.framing k) (ψ x) from Subtype.ext hy]
  · -- the elimination of a circle
    obtain ⟨N, ⟨k, ι, ψ, hι, hk, hψ, hψk, hb⟩, hN⟩ := exists_isFennRourkeBlowDown h
    obtain ⟨Ξ, g', hΞ, hfix, ⟨T', hf', hg'⟩, ⟨T'', hf'', hg''⟩, hglue⟩ :=
      SphereGluing.exists_isSurgeryMap_blowDown hι hk hψ hψk hb hf hg
    let A' : SpherePresentation := ⟨_, _, _, T', hf', hg'⟩
    let B : SpherePresentation := ⟨_, _, _, T'', hf'', hg''⟩
    refine ⟨A', B, isIsotopyStep_of_diffeomorph A A' (Equiv.refl _) (fun _ => false) hΞ.symm
      (fun i t => ?_) (fun _ => rfl) fun y => congrArg A.glue (Ξ.apply_symm_apply y),
      Or.inl ⟨k, ι, ψ, hι, hk, hψ, hψk, hb, fun x hx y hy => ?_⟩, isotopicB_of_isotopicB hN rfl⟩
    · conv_lhs => rw [Link.flip]; simp only [Equiv.refl_apply, cond_false]; rw [← hfix i t]
      exact Ξ.symm_apply_apply _
    · rw [show y = Kirby.fullTwistSphere (-A.link.framing k) (ψ x) from Subtype.ext hy]
      exact hglue x hx

end Checks.UnitCircle

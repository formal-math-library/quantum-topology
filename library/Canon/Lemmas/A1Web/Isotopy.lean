/-
Isotopy of A1-webs is an equivalence relation.
-/
import Canon.Lemmas.A1Web.Basic

/-!
# Isotopy of A1-webs

Isotopy of A1-webs in `(F, B)`, by isotopies of the surface `F` that fix the points of `B`, is
an equivalence relation: the isotopy that does not move, the inverse of an isotopy and the
composite of two isotopies are isotopies, and they fix `B` when the given ones do.  The marked
corners follow: a homeomorphism that carries the marked corners of one web into those of another
carries them onto those.

## Main results

* `Skein.A1WebSpace.Web.isotopic_equivalence`: isotopy of webs is an equivalence relation.
* `Skein.A1WebSpace.Web.Isotopic.mem_connectedComponentIn`: isotopic webs join the same marked
  points.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Skein.A1WebSpace.Web

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- The web `W'` is the image of the web `W` under the map `φ` of the surface: `φ` carries the
image of `W` onto that of `W'`, and whenever a set represents the marked corners of `W'` at the
image of a point, its preimage represents those of `W` at the point. -/
def IsImage (φ : F → F) (W W' : Web B) : Prop :=
  φ '' W.carrier = W'.carrier ∧
    ∀ (p : F) (N : Set F),
      W'.mark (φ p) = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 (φ p)) Prop) →
      W.mark p = ((fun q => φ q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop)

/-- The image of a web under a composite map. -/
theorem IsImage.comp {φ ψ : F → F} {W W' W'' : Web B} (h : IsImage φ W W')
    (h' : IsImage ψ W' W'') : IsImage (ψ ∘ φ) W W'' :=
  ⟨by rw [image_comp, h.1, h'.1], fun p N hN => h.2 p (ψ ⁻¹' N) (h'.2 (φ p) N hN)⟩

/-- For a homeomorphism, the marked corners of the image of a web are the images of the marked
corners of the web. -/
theorem IsImage.mark_iff (φ : F ≃ₜ F) {W W' : Web B} (h : IsImage φ W W') (p : F) (N : Set F) :
    W'.mark (φ p) = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 (φ p)) Prop) ↔
      W.mark p = ((fun q => φ q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  refine ⟨h.2 p N, fun hN => ?_⟩
  obtain ⟨N', hN'⟩ := exists_germ_eq (W'.mark (φ p))
  rw [hN']
  have h1 := h.2 p N' hN'
  rw [hN, germ_eq_iff] at h1
  rw [germ_eq_iff]
  have h2 : Filter.Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have := φ.symm.continuous.continuousAt (x := φ p)
    rwa [ContinuousAt, φ.symm_apply_apply] at this
  filter_upwards [h2.eventually h1] with x hx
  simpa using hx.symm

/-- The inverse of a homeomorphism that carries a web to another carries the second web to the
first. -/
theorem IsImage.symm (φ : F ≃ₜ F) {W W' : Web B} (h : IsImage φ W W') :
    IsImage φ.symm W' W := by
  refine ⟨by rw [← h.1, ← image_comp]; simp, fun q N hN => ?_⟩
  obtain ⟨p, rfl⟩ := φ.surjective q
  have hN' : W.mark p = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
    have hp : φ.symm (φ p) = p := φ.symm_apply_apply p
    rw [hp] at hN
    exact hN
  refine (h.mark_iff φ p (φ.symm ⁻¹' N)).2 ?_
  rw [hN', germ_eq_iff]
  exact Filter.Eventually.of_forall fun q => by simp

/-- Every web is isotopic to itself. -/
theorem Isotopic.refl (W : Web B) : W.Isotopic W :=
  ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, image_id _,
    fun _ _ h => h⟩

/-- Isotopy of webs is symmetric: the inverse of an isotopy that fixes `B` is one. -/
theorem Isotopic.symm {W W' : Web B} (h : W.Isotopic W') : W'.Isotopic W := by
  obtain ⟨Φ, h1, h0, hB, him⟩ := h
  have h1' : ∀ x, (Φ.symm x).1 = x.1 := fun x => by
    have := h1 (Φ.symm x)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  refine ⟨Φ.symm, h1', fun p => ?_, fun t b hb => ?_, ?_⟩
  · rw [← h0 p, Φ.symm_apply_apply, h0]
  · rw [← hB t b hb, Φ.symm_apply_apply, hB t b hb]
  · exact IsImage.symm (timeMap Φ.toHomeomorph h1 1) him

/-- Isotopy of webs is transitive: the composite of two isotopies that fix `B` is one. -/
theorem Isotopic.trans {W W' W'' : Web B} (h : W.Isotopic W') (h' : W'.Isotopic W'') :
    W.Isotopic W'' := by
  obtain ⟨Φ, h1, h0, hB, him⟩ := h
  obtain ⟨Ψ, k1, k0, kB, kim⟩ := h'
  refine ⟨Φ.trans Ψ, fun x => ?_, fun p => ?_, fun t b hb => ?_, ?_⟩
  · simp [k1, h1]
  · simp [k0, h0]
  · simp [kB t b hb, hB t b hb]
  · have hΦ : ∀ p, Φ (1, p) = (1, (Φ (1, p)).2) := fun p => Prod.ext (h1 _) rfl
    have hfun : (fun p => ((Φ.trans Ψ) (1, p)).2) =
        (fun p => (Ψ (1, p)).2) ∘ fun p => (Φ (1, p)).2 := by
      ext p
      simp only [Function.comp_apply]
      rw [← hΦ]
      rfl
    change IsImage (fun p => ((Φ.trans Ψ) (1, p)).2) W W''
    rw [hfun]
    exact IsImage.comp him kim

/-- **Isotopy of webs is an equivalence relation.** -/
theorem isotopic_equivalence : Equivalence (Isotopic (B := B)) :=
  ⟨Isotopic.refl, Isotopic.symm, Isotopic.trans⟩

/-- Two webs have the same isotopy class exactly when they are isotopic. -/
theorem quot_mk_eq_iff {W W' : Web B} :
    (Quot.mk Isotopic W : WebClass B) = Quot.mk Isotopic W' ↔ W.Isotopic W' := by
  rw [Quot.eq]
  exact isotopic_equivalence.eqvGen_iff

/-- Isotopic webs join the same marked points: the isotopy fixes them and carries the components of
the first web onto those of the second. -/
theorem Isotopic.mem_connectedComponentIn {W W' : Web B} (h : W.Isotopic W') {b b' : F}
    (hb : b ∈ B) (hb' : b' ∈ B) (hW : b' ∈ connectedComponentIn W.carrier b) :
    b' ∈ connectedComponentIn W'.carrier b := by
  obtain ⟨Φ, h1, -, hB, him, -⟩ := h
  have hfix : ∀ x ∈ B, timeMap Φ.toHomeomorph h1 1 x = x :=
    fun x hx => congrArg Prod.snd (hB 1 x hx)
  have h2 := mem_image_of_mem (timeMap Φ.toHomeomorph h1 1) hW
  rw [← connectedComponentIn_image_homeomorph, hfix b hb, hfix b' hb'] at h2
  exact him ▸ h2

end Skein.A1WebSpace.Web

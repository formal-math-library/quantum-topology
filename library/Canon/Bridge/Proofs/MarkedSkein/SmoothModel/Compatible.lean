/-
Charts which agree up to affine maps, for the smooth models of marked surfaces.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Charts which agree up to affine maps

Finitely many charts with values in the plane, each with a compact core, such that any two agree
up to an affine map near every common point of their cores, form a smooth family after shrinking
their domains to neighbourhoods of the cores.

## Main definitions

* `Canon.AgreesAffinely`: two maps to the plane differ near a point by an affine map.

## Main results

* `Canon.exists_windows_agreesAffinely`: the shrinking.
* `Canon.isSmoothFamily_of_agreesAffinely`: affinely agreeing charts form a smooth family.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- The map `f'` is, near the point, an affine map of the plane after the map `f`. -/
def AgreesAffinely (f f' : X → ℂ) (x : X) : Prop :=
  ∃ (A : ℂ ≃L[ℝ] ℂ) (c : ℂ), ∀ᶠ y in 𝓝 x, f' y = A (f y) + c

namespace AgreesAffinely

variable {f g k : X → ℂ} {x : X}

/-- A map agrees affinely with itself. -/
protected theorem refl (f : X → ℂ) (x : X) : AgreesAffinely f f x :=
  ⟨ContinuousLinearEquiv.refl ℝ ℂ, 0, Eventually.of_forall fun y => by simp⟩

/-- Affine agreement is symmetric. -/
protected theorem symm (h : AgreesAffinely f g x) : AgreesAffinely g f x := by
  obtain ⟨A, c, h⟩ := h
  refine ⟨A.symm, -A.symm c, h.mono fun y hy => ?_⟩
  rw [hy, map_add, A.symm_apply_apply, add_neg_cancel_right]

/-- Affine agreement is transitive. -/
protected theorem trans (h : AgreesAffinely f g x) (h' : AgreesAffinely g k x) :
    AgreesAffinely f k x := by
  obtain ⟨A, c, h⟩ := h
  obtain ⟨B, d, h'⟩ := h'
  refine ⟨A.trans B, B c + d, (h.and h').mono fun y hy => ?_⟩
  rw [hy.2, hy.1, map_add, ContinuousLinearEquiv.trans_apply, add_assoc]

/-- Affine agreement holds on an open set. -/
protected theorem eventually (h : AgreesAffinely f g x) :
    ∀ᶠ y in 𝓝 x, AgreesAffinely f g y := by
  obtain ⟨A, c, h⟩ := h
  exact h.eventually_nhds.mono fun y hy => ⟨A, c, hy⟩

end AgreesAffinely

/-- The points where two maps agree affinely form an open set. -/
theorem isOpen_setOf_agreesAffinely (f g : X → ℂ) : IsOpen {x | AgreesAffinely f g x} :=
  isOpen_iff_mem_nhds.2 fun _ h => h.eventually

/-- An affine map of the plane is regular. -/
theorem isRegularAt_affine (A : ℂ ≃L[ℝ] ℂ) (c z : ℂ) : IsRegularAt (fun w => A w + c) z :=
  .of_hasFDerivAt (A.contDiff.add contDiff_const).contDiffAt
    ((A : ℂ →L[ℝ] ℂ).hasFDerivAt.add_const c) A.bijective

/-- Charts that agree affinely have a regular change of coordinates. -/
theorem AgreesAffinely.isRegularAt {e e' : OpenPartialHomeomorph X ℂ} {x : X}
    (h : AgreesAffinely e e' x) (hx : x ∈ e.source) : IsRegularAt (e' ∘ e.symm) (e x) := by
  obtain ⟨A, c, h⟩ := h
  refine (isRegularAt_affine A c (e x)).congr_of_eventuallyEq ?_
  have hc : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have := e.continuousAt_symm (e.map_source hx)
    rwa [ContinuousAt, e.left_inv hx] at this
  filter_upwards [hc.eventually h, e.open_target.mem_nhds (e.map_source hx)] with z hz hzt
  rw [Function.comp_apply, hz, e.right_inv hzt]

/-- Charts any two of which agree affinely on their common domain form a smooth family. -/
theorem isSmoothFamily_of_agreesAffinely {𝒜 : Set (OpenPartialHomeomorph X ℂ)}
    (h : ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, ∀ x ∈ e.source, x ∈ e'.source → AgreesAffinely e e' x) :
    IsSmoothFamily 𝒜 := fun e he x hx χ hχ hxχ =>
  ((h e he χ hχ x hx hxχ).symm).isRegularAt hxχ

/-- Two compact sets meeting only inside an open set have neighbourhoods meeting only inside
it. -/
theorem exists_isOpen_inter_subset [T2Space X] {K K' G : Set X} (hK : IsCompact K)
    (hK' : IsCompact K') (hG : IsOpen G) (h : K ∩ K' ⊆ G) :
    ∃ U U' : Set X, IsOpen U ∧ IsOpen U' ∧ K ⊆ U ∧ K' ⊆ U' ∧ U ∩ U' ⊆ G := by
  obtain ⟨A₁, B₁, hA₁, hB₁, hKA₁, hKB₁, hd₁⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hK.diff hG) hK'
      (disjoint_left.2 fun x hx hx' => hx.2 (h ⟨hx.1, hx'⟩))
  refine ⟨A₁ ∪ G, B₁, hA₁.union hG, hB₁, fun x hx => ?_, hKB₁, fun x hx => ?_⟩
  · by_cases hxG : x ∈ G
    · exact Or.inr hxG
    · exact Or.inl (hKA₁ ⟨hx, hxG⟩)
  · exact hx.1.resolve_left fun hxA => disjoint_left.1 hd₁ hxA hx.2

/-- **Windows round the cores.**  If finitely many charts have compact cores in their domains and
any two agree affinely at the common points of their cores, then the cores have neighbourhoods in
the domains such that any two of the charts agree affinely on the intersection. -/
theorem exists_windows_agreesAffinely [T2Space X] {ι : Type*} [Finite ι]
    (e : ι → OpenPartialHomeomorph X ℂ) {K : ι → Set X} (hK : ∀ a, IsCompact (K a))
    (hKe : ∀ a, K a ⊆ (e a).source)
    (h : ∀ a b, a ≠ b → ∀ x ∈ K a ∩ K b, AgreesAffinely (e a) (e b) x) :
    ∃ U : ι → Set X, (∀ a, IsOpen (U a)) ∧ (∀ a, K a ⊆ U a) ∧ (∀ a, U a ⊆ (e a).source) ∧
      ∀ a b, ∀ x ∈ U a ∩ U b, AgreesAffinely (e a) (e b) x := by
  have hpair : ∀ a b, ∃ V V' : Set X, IsOpen V ∧ IsOpen V' ∧ K a ⊆ V ∧ K b ⊆ V' ∧
      (a ≠ b → V ∩ V' ⊆ {x | AgreesAffinely (e a) (e b) x}) := by
    intro a b
    by_cases hab : a ≠ b
    · obtain ⟨V, V', hV, hV', hKV, hKV', hVV'⟩ := exists_isOpen_inter_subset (hK a) (hK b)
        (isOpen_setOf_agreesAffinely (e a) (e b)) (fun x hx => h a b hab x hx)
      exact ⟨V, V', hV, hV', hKV, hKV', fun _ => hVV'⟩
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun hne => absurd hne hab⟩
  choose V V' hV hV' hKV hKV' hVV' using hpair
  refine ⟨fun a => (e a).source ∩ ⋂ b, V a b ∩ V' b a, fun a => (e a).open_source.inter
    (isOpen_iInter_of_finite fun b => (hV a b).inter (hV' b a)), fun a x hx =>
      ⟨hKe a hx, mem_iInter.2 fun b => ⟨hKV a b hx, hKV' b a hx⟩⟩,
    fun a => inter_subset_left, fun a b x hx => ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · exact AgreesAffinely.refl _ _
  · exact hVV' a b hab ⟨(mem_iInter.1 hx.1.2 b).1, (mem_iInter.1 hx.2.2 a).2⟩

end Canon

end

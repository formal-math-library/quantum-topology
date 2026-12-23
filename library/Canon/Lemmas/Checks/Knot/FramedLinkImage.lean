/-
Framed links are oriented submanifolds of space with a vector field, up to deformations of space.
-/
import Canon.Lemmas.Checks.Knot.FramedLinkDeformation
import Canon.Lemmas.Knot.OrientedImage

/-!
# Equivalence of framed links

Le and Murakami frame an oriented one-dimensional submanifold of space by a vector field along it,
and two framed links are isotopic if a one-parameter family of diffeomorphisms of space deforms the
one into the other.  The library parametrises framed links and numbers their components, and it
allows relabellings and smooth families of framed links.  The two relations agree.

## Main definitions and results

* `Checks.FramedLinkImage.image`: the submanifold under a framed link, with directions and field.
* `Checks.FramedLinkImage.equivalent_of_image_eq`: the parametrisation does not matter.
* `Checks.FramedLinkImage.equivalent_iff`: framed links up to deformations of space.
-/

open Set Function Knot
open scoped ContDiff Manifold

namespace Checks.FramedLinkImage

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The oriented submanifold with a vector field under a framed link: the triples of a point `x` of
the link, a tangent vector at `x` in the direction of the link, and the vector of the field at
`x`. -/
def image (L : FramedLink F n) : Set (F × F × F) :=
  {q | ∃ i t, ∃ a : ℝ, 0 < a ∧ (L.toFun i t, a • deriv (L.toFun i) t, L.framing i t) = q}

/-- The image of a framed link under a smooth map of space. -/
theorem image_eq_of_map {L K : FramedLink F n} {Φ : F → F} (hΦ : ContDiff ℝ ∞ Φ)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i t, Φ (L.toFun (σ i) t) = K.toFun i t ∧
      fderiv ℝ Φ (L.toFun (σ i) t) (L.framing (σ i) t) = K.framing i t) :
    (fun q : F × F × F => (Φ q.1, fderiv ℝ Φ q.1 q.2.1, fderiv ℝ Φ q.1 q.2.2)) '' image L =
      image K := by
  have hd : ∀ i t, fderiv ℝ Φ (L.toFun (σ i) t) (deriv (L.toFun (σ i)) t) = deriv (K.toFun i) t :=
    fun i t => by
      rw [← funext fun t => (h i t).1]
      exact ((hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((L.toLink.contDiff _).differentiable (by simp) t).hasDerivAt).deriv.symm
  ext q
  constructor
  · rintro ⟨-, ⟨i, t, a, ha, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ := σ.surjective i
    exact ⟨i, t, a, ha, by simp [h, hd]⟩
  · rintro ⟨i, t, a, ha, rfl⟩
    exact ⟨_, ⟨σ i, t, a, ha, rfl⟩, by simp [h, hd]⟩

/-- Framed links with the same image are equivalent: each component of the second is one of the
first after a change of parameter. -/
theorem equivalent_of_image_eq {L L' : FramedLink F n} (h : image L = image L') :
    L.Equivalent L' := by
  have hc : ∀ K : FramedLink F n, K.toLink.carrier = Prod.fst '' image K := fun K => by
    ext x
    simp only [Link.carrier, mem_iUnion, mem_range, mem_image]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
    · rintro ⟨-, ⟨i, t, a, -, rfl⟩, rfl⟩
      exact ⟨i, t, rfl⟩
  obtain ⟨σ, hσ⟩ := Link.exists_perm_range_subset_of_carrier_eq L.toLink L'.toLink
    ((hc L).trans (h ▸ (hc L').symm))
  have key : ∀ i s, ∃ t, ∃ a : ℝ, 0 < a ∧ L'.toFun i s = L.toFun (σ i) t ∧
      deriv (L'.toFun i) s = a • deriv (L.toFun (σ i)) t ∧
        L'.framing i s = L.framing (σ i) t := fun i s => by
    obtain ⟨j, t, a, ha, he⟩ := h.ge ⟨i, s, 1, one_pos, rfl⟩
    obtain ⟨t', ht'⟩ := hσ i ⟨s, rfl⟩
    simp only [one_smul, Prod.mk.injEq] at he
    obtain rfl : σ i = j := (L.toLink.injective (ht'.trans he.1.symm)).1
    exact ⟨t, a, ha, he.1.symm, he.2.1.symm, he.2.2.symm⟩
  have hex : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
      ∀ t, L'.toFun i t = L.toFun (σ i) (φ t) := fun i => by
    obtain ⟨t, a, ha, h1, h2, -⟩ := key i 0
    exact Link.exists_reparam_of_range_subset (L.toLink.contDiff _) (L.toLink.periodic _)
      (L.toLink.deriv_ne_zero _) (fun _ _ h => (L.toLink.injective h).2) (L'.toLink.contDiff i)
      (L'.toLink.periodic i) (L'.toLink.deriv_ne_zero i) (fun _ _ h => (L'.toLink.injective h).2)
      (hσ i) ⟨0, t, h1, a, ha, h2⟩
  choose φ hφ hpos hper hφL using hex
  let ψ : ℝ → Fin n → ℝ → ℝ := fun u i t => t + u * (φ i t - t)
  have hψ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => ψ p.1 i p.2 := fun i =>
    contDiff_snd.add (contDiff_fst.mul (((hφ i).comp contDiff_snd).sub contDiff_snd))
  have hψp : ∀ u i t, ψ u i (t + 2 * Real.pi) = ψ u i t + 2 * Real.pi := fun u i t => by
    simp only [ψ, hper]
    ring
  have hψd : ∀ u i t, HasDerivAt (ψ u i) (1 + u * (deriv (φ i) t - 1)) t := fun u i t =>
    (hasDerivAt_id' t).add
      ((((hφ i).differentiable (by simp) t).hasDerivAt.sub (hasDerivAt_id' t)).const_mul u)
  have hψ0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, 0 < 1 + u * (deriv (φ i) t - 1) := fun u hu i t => by
    rcases hu.1.eq_or_lt with h0 | h0
    · simp [← h0]
    · linarith [mul_pos h0 (hpos i t), hu.2]
  have hd : ∀ u i t, deriv (fun t => L.toFun (σ i) (ψ u i t)) t =
      (1 + u * (deriv (φ i) t - 1)) • deriv (L.toFun (σ i)) (ψ u i t) := fun u i t =>
    (((L.toLink.contDiff (σ i)).differentiable (by simp) _).hasDerivAt.scomp t (hψd u i t)).deriv
  refine FramedLink.equivalent_iff.2 ⟨σ, FramedLink.isotopic_of_family _ _
    (fun u i t => L.toFun (σ i) (ψ u i t)) (fun u i t => L.framing (σ i) (ψ u i t))
    (fun i => (L.toLink.contDiff _).comp (hψ i)) (fun i => (L.contDiff_framing _).comp (hψ i))
    (fun u _ i t => ?_) (fun u hu i t => ?_) (fun u hu i j s t he => ?_) (fun u _ i t => ?_)
    (fun u hu i t c hc => ?_) (fun i t => ?_) (fun i t => ?_) (fun i t => ?_) (fun i t => ?_)⟩
  · simp only [hψp, L.toLink.periodic (σ i) (ψ u i t)]
  · rw [hd]
    exact smul_ne_zero (hψ0 u hu i t).ne' (L.toLink.deriv_ne_zero _ _)
  · obtain ⟨hij, k, hk⟩ := L.toLink.injective he
    obtain rfl := σ.injective hij
    have hmono : StrictMono (ψ u i) := strictMono_of_deriv_pos fun t => by
      rw [(hψd u i t).deriv]
      exact hψ0 u hu i t
    refine ⟨rfl, k, ?_⟩
    rw [hmono.injective ((sub_eq_iff_eq_add'.1 hk).trans
      (Link.add_int_mul_two_pi_of_add_two_pi (hψp u i) t k).symm), add_sub_cancel_left]
  · simp only [hψp, L.periodic_framing (σ i) (ψ u i t)]
  · rw [hd, smul_smul] at hc
    exact L.not_tangent _ _ _ hc
  · simp [ψ]
  · simp [ψ]
  · simp [ψ, hφL]
  · obtain ⟨s, -, -, h1, -, h2⟩ := key i t
    obtain ⟨-, k, hk⟩ := L.toLink.injective ((hφL i t).symm.trans h1)
    have := (L.periodic_framing (σ i)).int_mul k s
    rw [← hk, add_sub_cancel] at this
    simpa [ψ] using this.trans h2.symm

/-- **Framed links as submanifolds with a field.**  In a space of dimension three two framed links
are equivalent exactly when a one-parameter family of diffeomorphisms of space, from the identity
on, deforms the one oriented submanifold, with its field, into the other. -/
theorem equivalent_iff [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F = 3)
    {L L' : FramedLink F n} :
    L.Equivalent L' ↔ ∃ Θ : ℝ → F → F, Manifold.IsSupportedFamily univ Θ ∧
      (fun q : F × F × F => (Θ 1 q.1, fderiv ℝ (Θ 1) q.1 q.2.1, fderiv ℝ (Θ 1) q.1 q.2.2)) ''
        image L = image L' := by
  constructor
  · intro h
    obtain ⟨σ, h⟩ := FramedLink.equivalent_iff.1 h
    obtain ⟨Θ, hΘ, h⟩ := (FramedLinkDeformation.isotopicB_iff hF).1 h
    exact ⟨Θ, hΘ, image_eq_of_map (hΘ.contDiff 1) σ h⟩
  · rintro ⟨Θ, hΘ, h⟩
    have hs : ContDiff ℝ ∞ (Θ 1) := hΘ.contDiff 1
    have hinj : ∀ x, Injective (fderiv ℝ (Θ 1) x) := fun x => (hΘ.bijective_fderiv 1 x).injective
    have hd : ∀ i t, deriv (fun t => Θ 1 (L.toFun i t)) t =
        fderiv ℝ (Θ 1) (L.toFun i t) (deriv (L.toFun i) t) := fun i t =>
      ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((L.toLink.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
    let K : FramedLink F n := FramedLink.ofContDiff (fun i t => Θ 1 (L.toFun i t))
      (fun i t => fderiv ℝ (Θ 1) (L.toFun i t) (L.framing i t))
      (fun i => hs.comp (L.toLink.contDiff i)) (L.toLink.periodic_comp_left (Θ 1))
      (fun i t h0 => L.toLink.deriv_ne_zero i t (hinj _ ((hd i t ▸ h0).trans (map_zero _).symm)))
      (L.toLink.injective_comp_left (hΘ.bijective 1).injective)
      (fun i => ((hs.fderiv_right (m := ∞) (by simp)).comp (L.toLink.contDiff i)).clm_apply
        (L.contDiff_framing i))
      (fun i t => by simp only [L.toLink.periodic i t, L.periodic_framing i t])
      (fun i t c h0 => L.not_tangent i t c (hinj _ (by rw [h0, hd, map_smul])))
    have hK : L.IsotopicB K :=
      (FramedLinkDeformation.isotopicB_iff hF).2 ⟨Θ, hΘ, fun _ _ => ⟨rfl, rfl⟩⟩
    exact hK.equivalent.trans (equivalent_of_image_eq
      ((image_eq_of_map hs 1 fun _ _ => ⟨rfl, rfl⟩).symm.trans h))

end Checks.FramedLinkImage

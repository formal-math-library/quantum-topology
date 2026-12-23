/-
The ends of the axis of a line window may be moved on the surface.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeSurface
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Line windows between two points

Isotopies carry line windows to line windows, with the same line sum.  A point of a surface may be
moved to another point near it by an isotopy that keeps the surface and one more point of it.

## Main definitions

* `RefinedNotions.EmbeddedLocal.IsLineWindow Ω U p q f m`: in the window `f` the axis runs from `p` to
  `q` and the surface `U` consists of `m + 1` parallel planes.

## Main results

* `RefinedNotions.EmbeddedLocal.TubeTheory.lineSum_image`: isotopies do not change the line sum.
* `RefinedNotions.EmbeddedLocal.exists_eventually_eq`: what does not change under such isotopies is
  constant on the connected parts of a surface.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- In the window `f` the set `U` consists of the planes `re z = 1, …, m + 1`, and the axis runs
from the point `p` in the first to the point `q` in the last one. -/
structure IsLineWindow (Ω U : Set (ℂ × ℝ)) (p q : ℂ × ℝ) (f : ℂ × ℝ → ℂ × ℝ) (m : ℕ) : Prop where
  isWindow : IsWindow Ω f
  preimage_eq : f ⁻¹' U = planes (m + 1)
  apply_one : f (1, 0) = p
  apply_last : f (m + 1, 0) = q

variable {Ω U : Set (ℂ × ℝ)} {p q : ℂ × ℝ} {f f' : ℂ × ℝ → ℂ × ℝ} {m m' : ℕ}
  {Θ : ℝ → ℂ × ℝ → ℂ × ℝ}

/-- A line window starts on the surface. -/
theorem IsLineWindow.left_mem (h : IsLineWindow Ω U p q f m) : p ∈ U := by
  rw [← h.apply_one, ← mem_preimage, h.preimage_eq]
  exact ⟨0, by simp⟩

/-- A line window ends on the surface. -/
theorem IsLineWindow.right_mem (h : IsLineWindow Ω U p q f m) : q ∈ U := by
  rw [← h.apply_last, ← mem_preimage, h.preimage_eq]
  exact ⟨Fin.last m, by simp⟩

/-- The ends of a line window lie inside. -/
theorem IsLineWindow.left_mem_inter
    (h : IsLineWindow Ω U p q f m) : p ∈ U ∩ Ω :=
  ⟨h.left_mem, h.isWindow.range_subset ⟨_, h.apply_one⟩⟩

/-- The ends of a line window lie inside. -/
theorem IsLineWindow.right_mem_inter
    (h : IsLineWindow Ω U p q f m) : q ∈ U ∩ Ω :=
  ⟨h.right_mem, h.isWindow.range_subset ⟨_, h.apply_last⟩⟩

/-- Windows after an isotopy. -/
theorem isWindow_comp (hf : IsWindow Ω f) (hΘ : IsSupportedFamily Ω Θ) (t : ℝ) :
    IsWindow Ω (Θ t ∘ f) := by
  refine ⟨(hΘ.contDiff t).comp hf.contDiff, (hΘ.bijective t).1.comp hf.injective, fun x => ?_, ?_⟩
  · rw [fderiv_comp x ((hΘ.contDiff t).differentiable (by simp) _)
      (hf.contDiff.differentiable (by simp) x)]
    exact (hΘ.bijective_fderiv t _).comp (hf.bijective_fderiv x)
  · rintro _ ⟨x, rfl⟩
    exact hΘ.mapsTo t (hf.range_subset (mem_range_self x))

/-- An isotopy carries line windows to line windows. -/
theorem IsLineWindow.move (h : IsLineWindow Ω U p q f m) (hΘ : IsSupportedFamily Ω Θ) (t : ℝ) :
    IsLineWindow Ω (Θ t '' U) (Θ t p) (Θ t q) (Θ t ∘ f) m :=
  ⟨isWindow_comp h.isWindow hΘ t, by rw [preimage_comp, preimage_image_eq _ (hΘ.bijective t).1,
    h.preimage_eq], congrArg (Θ t) h.apply_one, congrArg (Θ t) h.apply_last⟩

/-- The stages of a supported family are the ends of others. -/
theorem isSupportedFamily_stage (hΘ : IsSupportedFamily Ω Θ) (t : ℝ) :
    ∃ Ψ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily Ω Ψ ∧ Ψ 1 = Θ t :=
  ⟨_, hΘ.reparam (a := fun s => s * t) (by fun_prop) (zero_mul t), by simp⟩

namespace TubeTheory

variable {V : Type*} [AddCommGroup V] (L : TubeTheory Ω V)

/-- An isotopy carries surfaces to surfaces. -/
theorem isSurface_image (hU : L.IsSurface U) (hΘ : IsSupportedFamily Ω Θ) (t : ℝ) :
    L.IsSurface (Θ t '' U) := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, K, hK, hKΩ, hid⟩ := id hΘ
  refine L.change hU ?_ ?_ hK hKΩ fun p hp => ?_
  · rw [image_eq_preimage_of_inverse (fun q => (hinv t q).1) fun q => (hinv t q).2]
    exact (L.isClosed hU).preimage (hΘ'.contDiff t).continuous
  · rintro _ ⟨⟨p, hp, rfl⟩, hpΩ⟩
    exact (L.isSurfaceAt hU p ⟨hp, (hΘ.mem_iff t p).1 hpΩ⟩).image_of_isSupportedFamily hΘ t
  · conv_lhs => rw [← hid t p hp]
    exact (hΘ.bijective t).1.mem_set_image

/-- The class of the stages of an isotopy. -/
theorem cls_image (hU : L.IsSurface U) (hΘ : IsSupportedFamily Ω Θ) (t : ℝ) :
    L.cls (Θ t '' U) = L.cls U := by
  obtain ⟨Ψ, hΨ, h⟩ := isSupportedFamily_stage hΘ t
  exact (L.cls_eq_of_isotopicIn hU (L.isSurface_image hU hΘ t)
    ⟨Ψ, hΨ, fun x => by rw [h, (hΘ.bijective t).1.mem_set_image]⟩).symm

/-- A map carries the set with a model put in to the image with the same model put in. -/
theorem image_implant {g : ℂ × ℝ → ℂ × ℝ} (hg : Injective g) (M : Set (ℂ × ℝ)) :
    g '' implant f U M = implant (g ∘ f) (g '' U) M := by
  rw [implant, implant, image_union, image_sdiff hg, ← range_comp, image_image]
  rfl

/-- **Isotopies do not change the line sum.** -/
theorem lineSum_image (hU : L.IsSurface U) (hf : IsWindow Ω f) (h : f ⁻¹' U = planes (m + 1))
    (hΘ : IsSupportedFamily Ω Θ) (t : ℝ) :
    L.lineSum (Θ t ∘ f) (Θ t '' U) m = L.lineSum f U m := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [← image_implant (hΘ.bijective t).1, ← image_implant (hΘ.bijective t).1,
    L.cls_image (L.isSurface_implant_tubedPlanes hU hf h (by omega)) hΘ,
    L.cls_image (L.isSurface_implant_handledPlanes hU hf h (by omega)) hΘ]

end TubeTheory

/-! ### Moving a point on a surface -/

/-- **Moving a point on a surface.**  Near each point of a surface one point of it may be moved to
another one, without moving the surface and a given point `q` of it. -/
theorem exists_move_near (hΩ : IsOpen Ω) {z : ℂ × ℝ} (hz : z ∈ U ∩ Ω) (hs : IsSurfaceAt U z)
    (hq : q ∈ U) :
    (∃ᶠ u in 𝓝 z, u ∈ U ∧ u ≠ q) ∧ ∃ N ∈ 𝓝 z, ∀ x ∈ N, ∀ y ∈ N, x ∈ U → y ∈ U → x ≠ q → y ≠ q →
      ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily Ω Θ ∧ Θ 1 '' U = U ∧ Θ 1 x = y ∧ Θ 1 q = q := by
  obtain ⟨e, he, he0, hpl⟩ := ComparisonTheorems.WehrliEmbedded.exists_planeWindow hs hz.1
    (hΩ.sdiff ((finite_singleton q).subset (t := {q} \ {z}) sdiff_subset).isClosed)
    ⟨hz.2, fun h => h.2 rfl⟩
  have hP0 : ∀ a : ℂ, e (a, 0) = q → a = 0 := fun a ha => by
    by_contra h0
    refine (he.range_subset (mem_range_self (a, (0 : ℝ)))).2 ⟨ha, fun h1 => h0 ?_⟩
    exact congrArg Prod.fst (he.injective ((mem_singleton_iff.1 h1).trans he0.symm))
  have hc := he.contDiff.continuous
  refine ⟨?_, range e, he.isOpenEmbedding.isOpen_range.mem_nhds ⟨0, he0⟩, ?_⟩
  · have h1 : Tendsto (fun a : ℂ => e (a, 0)) (𝓝[≠] 0) (𝓝 z) := by
      rw [← he0]
      exact ((hc.comp (by fun_prop : Continuous fun a : ℂ => (a, (0 : ℝ)))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact ⟨(hpl _).2 rfl, fun h => ha (hP0 a h)⟩
  · rintro _ ⟨⟨a, s⟩, rfl⟩ _ ⟨⟨b, t⟩, rfl⟩ hx hy hxq hyq
    obtain rfl : s = 0 := (hpl _).1 hx
    obtain rfl : t = 0 := (hpl _).1 hy
    set B : Set ℂ := {a | e (a, 0) = q}
    have hB : B.Finite := (finite_singleton 0).subset hP0
    obtain ⟨Φ, hΦ, hΦa⟩ := exists_isSupportedFamily_apply_eq hB.isClosed.isOpen_compl
      (hB.countable.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected
      (x := a) (y := b) hxq hyq
    obtain ⟨χ, hχ, -, hχ1, C, hC, -, hχ0⟩ := exists_contDiff_eq_one_near
      (isCompact_singleton (x := (0 : ℝ))) isOpen_univ (subset_univ _)
    have hχ1 : χ 0 = 1 := (eventually_nhdsSet_iff_forall.1 hχ1 0 rfl).self_of_nhds
    obtain ⟨R, hR, hRe⟩ := (hΦ.fibre_fst hχ hC (subset_univ C) hχ0).exists_conj
      (hB.isClosed.isOpen_compl.prod isOpen_univ) he.contDiff.contDiffOn he.injective.injOn
      fun x _ => he.bijective_fderiv x
    refine ⟨R, hR.mono ((image_subset_range _ _).trans (he.range_subset.trans sdiff_subset)), ?_,
      ?_, hR.eq_of_notMem 1 ?_⟩
    · have hRU : R 1 ⁻¹' U = U := by
        ext v
        by_cases hv : v ∈ e '' (Bᶜ ×ˢ univ)
        · obtain ⟨q, hq, rfl⟩ := hv
          rw [mem_preimage, hRe 1 q hq, hpl, hpl]
        · rw [mem_preimage, hR.eq_of_notMem 1 hv]
      conv_lhs => rw [← hRU]
      exact (hR.bijective 1).surjective.image_preimage _
    · rw [hRe 1 (a, 0) ⟨hxq, mem_univ _⟩]
      simp only [hχ1, one_mul, hΦa]
    · rintro ⟨⟨c, s⟩, hc, h⟩
      obtain rfl : s = 0 := (hpl _).1 (h ▸ hq)
      exact hc.1 h

/-- A function of the points of a surface which does not change if a point is moved, while the
surface and the point `q` are kept, is constant near each connected part of the surface. -/
theorem exists_eventually_eq (hΩ : IsOpen Ω) (hs : ∀ p ∈ U ∩ Ω, IsSurfaceAt U p) (hq : q ∈ U)
    {α : Type*} {F : ℂ × ℝ → α} (hF : ∀ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily Ω Θ →
      Θ 1 '' U = U → Θ 1 q = q → ∀ x ∈ U ∩ Ω, x ≠ q → F (Θ 1 x) = F x)
    {T : Set (ℂ × ℝ)} (hT : IsPreconnected T) (hTU : T ⊆ U ∩ Ω) {a b : ℂ × ℝ} (ha : a ∈ T)
    (hb : b ∈ T) : ∃ v, (∀ᶠ u in 𝓝 a, u ∈ U → u ≠ q → F u = v) ∧
      ∀ᶠ u in 𝓝 b, u ∈ U → u ≠ q → F u = v := by
  have key : ∀ a ∈ T, ∃ v, ∀ᶠ b in 𝓝 a, ∀ᶠ u in 𝓝 b, u ∈ U → u ≠ q → F u = v := fun a ha => by
    obtain ⟨h1, N, hN, h2⟩ := exists_move_near hΩ (hTU ha) (hs a (hTU ha)) hq
    have hN' : N ∩ Ω ∈ 𝓝 a := inter_mem hN (hΩ.mem_nhds (hTU ha).2)
    obtain ⟨u, ⟨huU, huq⟩, huN, huΩ⟩ := (h1.and_eventually hN').exists
    refine ⟨F u, eventually_eventually_nhds.2 ?_⟩
    filter_upwards [hN'] with u' hu' hu'U hu'q
    obtain ⟨Θ, hΘ, hΘU, hΘu, hΘq⟩ := h2 u huN u' hu'.1 huU hu'U huq hu'q
    rw [← hΘu, hF Θ hΘ hΘU hΘq u ⟨huU, huΩ⟩ huq]
  refine hT.induction₂' (fun a b => ∃ v, (∀ᶠ u in 𝓝 a, u ∈ U → u ≠ q → F u = v) ∧
    ∀ᶠ u in 𝓝 b, u ∈ U → u ≠ q → F u = v) (fun a ha => ?_) (fun a b c _ hb _ => ?_) ha hb
  · obtain ⟨v, hv⟩ := key a ha
    filter_upwards [nhdsWithin_le_nhds hv] with b hb
    exact ⟨⟨v, hv.self_of_nhds, hb⟩, v, hb, hv.self_of_nhds⟩
  · rintro ⟨v, hav, hbv⟩ ⟨v', hbv', hcv'⟩
    obtain ⟨u, ⟨huU, huq⟩, h1, h2⟩ := ((exists_move_near hΩ (hTU hb) (hs b (hTU hb))
      hq).1.and_eventually (hbv.and hbv')).exists
    rw [← h1 huU huq, h2 huU huq] at hav
    exact ⟨v', hav, hcv'⟩

end RefinedNotions.EmbeddedLocal

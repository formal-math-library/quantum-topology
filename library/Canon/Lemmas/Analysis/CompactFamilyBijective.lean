/-
Compactly supported families of local diffeomorphisms of a vector space which start at the
identity consist of bijections.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.Connected
import Canon.Lemmas.Analysis.SmoothPush

/-!
# Families of compactly supported local diffeomorphisms

A smooth family of maps of a finite-dimensional space, the identity outside one compact set,
with nowhere vanishing Jacobian and starting at the identity, consists of bijections: each member
has open and closed range, and the parameters at which a member is injective form an open and
closed subset of the interval.

## Main result

* `CompactFamily.bijective`: the members are bijective.
-/

open Set Filter
open scoped Topology ContDiff

namespace CompactFamily

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Φ : ℝ → F → F} {C : Set F}

/-- A map with nowhere vanishing Jacobian which is the identity outside a compact set is onto. -/
theorem surjective_of_eq_self {τ : F → F} (hτ : ContDiff ℝ ∞ τ)
    (hdet : ∀ p, (fderiv ℝ τ p).det ≠ 0) (hC : IsCompact C) (hfix : ∀ p, p ∉ C → τ p = p) :
    Function.Surjective τ := by
  have hopen : IsOpen (range τ) := (SmoothPush.isOpenMap_of_det_ne_zero hτ hdet).isOpen_range
  have hr : range τ = τ '' C ∪ closure Cᶜ := by
    refine Subset.antisymm ?_ (union_subset (image_subset_range _ _) fun p hp => ?_)
    · rintro _ ⟨p, rfl⟩
      by_cases hp : p ∈ C
      · exact Or.inl (mem_image_of_mem τ hp)
      · exact Or.inr (subset_closure (by rw [hfix p hp]; exact hp))
    · refine ⟨p, ?_⟩
      exact closure_minimal hfix (isClosed_eq hτ.continuous continuous_id) hp
  have hclosed : IsClosed (range τ) := by
    rw [hr]
    exact (hC.image hτ.continuous).isClosed.union isClosed_closure
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ (range_nonempty τ))

/-- The map which remembers the parameter of a family is a local homeomorphism where the member
has non-vanishing Jacobian. -/
theorem exists_equiv_hasStrictFDerivAt (hΦ : ContDiff ℝ ∞ fun q : ℝ × F => Φ q.1 q.2) {s : ℝ}
    {p : F} (hdet : (fderiv ℝ (Φ s) p).det ≠ 0) :
    ∃ L : (ℝ × F) ≃L[ℝ] ℝ × F,
      HasStrictFDerivAt (fun q : ℝ × F => (q.1, Φ q.1 q.2)) (L : ℝ × F →L[ℝ] ℝ × F) (s, p) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  set D := fderiv ℝ (fun q : ℝ × F => Φ q.1 q.2) (s, p) with hD
  set A := (ContinuousLinearMap.fst ℝ ℝ F).prod D with hA
  have hcomp : HasFDerivAt (Φ s) (D.comp (ContinuousLinearMap.inr ℝ ℝ F)) p :=
    ((hΦ.differentiable (by simp) (s, p)).hasFDerivAt).comp p (hasFDerivAt_prodMk_right s p)
  rw [hcomp.fderiv] at hdet
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
    obtain ⟨a, u⟩ := v
    have ha : a = 0 := congrArg Prod.fst hv
    have hu : D (a, u) = 0 := congrArg Prod.snd hv
    subst ha
    have h1 := ((D.comp (ContinuousLinearMap.inr ℝ ℝ F)).toContinuousLinearEquivOfDetNeZero
      hdet).injective (a₁ := u) (a₂ := 0) (by
        show D (0, u) = D (0, (0 : F))
        rw [hu, Prod.mk_zero_zero, map_zero])
    rw [h1]
    rfl
  refine ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv, ?_⟩
  have hs : HasStrictFDerivAt (fun q : ℝ × F => Φ q.1 q.2) D (s, p) :=
    hΦ.contDiffAt.hasStrictFDerivAt (by simp)
  exact (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (s, p))).prodMk hs

/-- **The members are bijective.**  If a smooth family of maps is the identity outside one
compact set, starts at the identity and has nowhere vanishing Jacobian, its members at the
parameters of `[0, 1]` are bijective. -/
theorem bijective (hΦ : ContDiff ℝ ∞ fun q : ℝ × F => Φ q.1 q.2) (hC : IsCompact C)
    (hfix : ∀ s p, p ∉ C → Φ s p = p) (h0 : ∀ p, Φ 0 p = p)
    (hdet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (fderiv ℝ (Φ s) p).det ≠ 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Function.Bijective (Φ s) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hsm : ∀ u, ContDiff ℝ ∞ (Φ u) := fun u =>
    hΦ.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : F => (u, p)))
  refine ⟨?_, surjective_of_eq_self (hsm s) (hdet s hs) hC (hfix s)⟩
  set H : ℝ × F → ℝ × F := fun q => (q.1, Φ q.1 q.2) with hH
  set K := C ∪ (fun q : ℝ × F => Φ q.1 q.2) '' (Icc 0 1 ×ˢ C) with hK
  have hKc : IsCompact K := hC.union ((isCompact_Icc.prod hC).image hΦ.continuous)
  -- the parameters and pairs near which the family is injective
  set O : Set (ℝ × F × F) :=
    {z | ∃ V : Set (ℝ × F), IsOpen V ∧ InjOn H V ∧ (z.1, z.2.1) ∈ V ∧ (z.1, z.2.2) ∈ V} with hO
  have hOo : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨V, hV, hinj, h1, h2⟩
    have e1 : Continuous fun z : ℝ × F × F => (z.1, z.2.1) := by fun_prop
    have e2 : Continuous fun z : ℝ × F × F => (z.1, z.2.2) := by fun_prop
    filter_upwards [(e1.continuousAt.preimage_mem_nhds (hV.mem_nhds h1)),
      (e2.continuousAt.preimage_mem_nhds (hV.mem_nhds h2))] with y hy1 hy2
    exact ⟨V, hV, hinj, hy1, hy2⟩
  set N := (Icc (0 : ℝ) 1 ×ˢ (K ×ˢ K) ∩ {z | Φ z.1 z.2.1 = Φ z.1 z.2.2}) \ O with hN
  have hNc : IsCompact N :=
    ((isCompact_Icc.prod (hKc.prod hKc)).inter_right (isClosed_eq
      (hΦ.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      (hΦ.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).diff hOo
  -- a parameter is bad exactly when it is below `N`
  have hbad : ∀ u ∈ Icc (0 : ℝ) 1, ¬Function.Injective (Φ u) ↔ u ∈ Prod.fst '' N := by
    intro u hu
    constructor
    · intro hni
      simp only [Function.Injective, not_forall] at hni
      obtain ⟨p, q, he, hne⟩ := hni
      have hmem : ∀ a b, Φ u a = Φ u b → a ≠ b → a ∈ K := fun a b hab hne' => by
        by_cases ha : a ∈ C
        · exact Or.inl ha
        · by_cases hb : b ∈ C
          · exact Or.inr ⟨(u, b), ⟨hu, hb⟩, by simpa [hfix u a ha] using hab.symm⟩
          · exact absurd (by rwa [hfix u a ha, hfix u b hb] at hab) hne'
      refine ⟨(u, p, q), ⟨⟨⟨hu, hmem p q he hne, hmem q p he.symm (Ne.symm hne)⟩, he⟩, ?_⟩, rfl⟩
      rintro ⟨V, -, hinj, h1, h2⟩
      exact hne (congrArg Prod.snd (hinj h1 h2 (Prod.ext rfl he)))
    · rintro ⟨⟨u', p, q⟩, ⟨⟨-, he⟩, hnO⟩, rfl⟩ hinj
      obtain rfl : p = q := hinj he
      obtain ⟨L, hL⟩ := exists_equiv_hasStrictFDerivAt hΦ (hdet u' hu p)
      exact hnO ⟨(hL.toOpenPartialHomeomorph H).source, (hL.toOpenPartialHomeomorph H).open_source,
        by simpa using (hL.toOpenPartialHomeomorph H).injOn,
        hL.mem_toOpenPartialHomeomorph_source, hL.mem_toOpenPartialHomeomorph_source⟩
  -- the bad parameters also form an open subset of the interval
  have hopen : ∀ u ∈ Icc (0 : ℝ) 1, ¬Function.Injective (Φ u) →
      ∀ᶠ v in 𝓝 u, ¬Function.Injective (Φ v) := by
    intro u hu hni
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨p, q, he, hne⟩ := hni
    obtain ⟨A, B, hA, hB, hpA, hqB, hAB⟩ := t2_separation hne
    have himg : ∀ a : F, ∀ A : Set F, IsOpen A → a ∈ A →
        H '' (univ ×ˢ A) ∈ 𝓝 (u, Φ u a) := fun a A hA ha => by
      obtain ⟨L, hL⟩ := exists_equiv_hasStrictFDerivAt hΦ (hdet u hu a)
      rw [show (u, Φ u a) = H (u, a) from rfl, ← hL.map_nhds_eq_of_equiv]
      exact image_mem_map ((isOpen_univ.prod hA).mem_nhds ⟨trivial, ha⟩)
    have hboth := inter_mem (himg p A hA hpA) (he ▸ himg q B hB hqB)
    have hc : ContinuousAt (fun v : ℝ => (v, Φ u p)) u :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hc.preimage_mem_nhds hboth] with v hv hinj
    obtain ⟨⟨⟨a, a'⟩, ⟨-, ha⟩, ea⟩, ⟨b, b'⟩, ⟨-, hb⟩, eb⟩ := hv
    obtain rfl : a = v := congrArg Prod.fst ea
    obtain rfl : b = a := congrArg Prod.fst eb
    exact disjoint_left.1 hAB ha
      (hinj ((congrArg Prod.snd ea).trans (congrArg Prod.snd eb).symm) ▸ hb)
  by_contra hni
  set T : Set (Icc (0 : ℝ) 1) := {u | ¬Function.Injective (Φ u)} with hT
  have hTeq : T = Subtype.val ⁻¹' (Prod.fst '' N) := Set.ext fun u => hbad u u.2
  have hTo : IsOpen T := isOpen_iff_mem_nhds.2 fun u hu =>
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hopen u u.2 hu)
  have hTc : IsClosed T := hTeq ▸
    (hNc.image continuous_fst).isClosed.preimage continuous_subtype_val
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have h := IsClopen.eq_univ ⟨hTc, hTo⟩ ⟨⟨s, hs⟩, hni⟩
  have h0' : (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ T := h ▸ mem_univ _
  exact h0' fun a b hab => by rwa [h0, h0] at hab

end CompactFamily

/-
A bicollar of a level from a family transverse to it.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# A bicollar from a transversal family

A family of parallel copies of a compact level of a function, along which the function increases,
can be reparametrised so that the function is the parameter.  Where the function on the copies
does not depend on the point, neither does the change of parameter.

## Main results

* `Manifold.exists_bicollar_of_transversal`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [T2Space L]
  [CompactSpace L]
  {W : Type*} [TopologicalSpace W] [ChartedSpace G W] [IsManifold J ∞ W] [T2Space W]
  [CompactSpace W]

/-- **A bicollar from a transversal family.** -/
theorem exists_bicollar_of_transversal {f : W → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    {β₀ : ℝ × L → W} (hβ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) J ∞ β₀)
    (hzero : ∀ x, f x = 0 ↔ ∃ y, β₀ (0, y) = x) (hinj : Injective fun y => β₀ (0, y))
    (hbij : ∀ y, Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) J β₀ ((0 : ℝ), y)))
    (hpos : ∀ y, ∃ d > (0 : ℝ), HasDerivAt (fun s => f (β₀ (s, y))) d 0) :
    ∃ (δ η : ℝ) (σ : ℝ × L → ℝ), 0 < δ ∧ 0 < η ∧ (∀ y, σ (0, y) = 0) ∧
      (∀ p : ℝ × L, |p.1| < δ → |σ p| < η ∧ f (β₀ (σ p, p.2)) = p.1 ∧
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) J ∞ (fun q => β₀ (σ q, q.2)) p) ∧
      InjOn (fun q => β₀ (σ q, q.2)) {p | |p.1| < δ} ∧
      (∀ x, |f x| < δ → ∃ p : ℝ × L, |p.1| < δ ∧ β₀ (σ p, p.2) = x) ∧
      ∀ s y, |s| < η → σ (f (β₀ (s, y)), y) = s := by
  rcases isEmpty_or_nonempty L with hL | hL
  · obtain ⟨δ, hδ, hfar⟩ : ∃ δ > (0 : ℝ), ∀ x, δ ≤ |f x| := by
      rcases isEmpty_or_nonempty W with hW | hW
      · exact ⟨1, one_pos, fun x => isEmptyElim x⟩
      obtain ⟨z, -, hz⟩ :=
        isCompact_univ.exists_isMinOn univ_nonempty (hf.continuous.abs.continuousOn (s := univ))
      refine ⟨|f z|, abs_pos.2 fun h0 => ?_, fun x => hz (mem_univ x)⟩
      obtain ⟨y, -⟩ := (hzero z).1 h0
      exact isEmptyElim y
    exact ⟨δ, 1, fun _ => 0, hδ, one_pos, fun y => isEmptyElim y, fun p => isEmptyElim p.2,
      fun p => isEmptyElim p.2, fun x hx => absurd hx (not_lt.2 (hfar x)),
      fun _ y => isEmptyElim y⟩
  have : FiniteDimensional ℝ (ℝ × E) := inferInstance
  let Φ : ℝ × L → ℝ × L := fun p => (f (β₀ p), p.2)
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ Φ :=
    (hf.comp hβ).prodMk contMDiff_snd
  have hint : ∀ p : ℝ × L, (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).IsInteriorPoint p := fun _ =>
    BoundarylessManifold.isInteriorPoint
  have hfz : ∀ y, f (β₀ (0, y)) = 0 := fun y => (hzero _).2 ⟨y, rfl⟩
  have hΦ0 : ∀ y, Φ (0, y) = (0, y) := fun y => Prod.ext (hfz y) rfl
  -- the differential of the change of parameter on the level
  have hΦb : ∀ y, Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) Φ
      ((0 : ℝ), y)) := fun y => by
    have hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (f ∘ β₀) ((0 : ℝ), y) :=
      (hf.comp hβ).mdifferentiableAt (by simp)
    set A := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) Φ ((0 : ℝ), y) with hA
    have hA' : ∀ v : ℝ × E, A v =
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (f ∘ β₀) ((0 : ℝ), y) v, v.2) := fun v => by
      rw [hA, show Φ = fun p => ((f ∘ β₀) p, p.2) from rfl, mfderiv_prodMk hg mdifferentiableAt_snd,
        mfderiv_snd]
      rfl
    obtain ⟨d, hd, hderiv⟩ := hpos y
    have hline : ∀ a : ℝ, (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (f ∘ β₀) ((0 : ℝ), y)
        (a, (0 : E)) : ℝ) = a * d := fun a => by
      have h := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (f := fun s : ℝ => (s, y)) (0 : ℝ) hg
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
      rw [mfderiv_prod_left, mfderiv_eq_fderiv,
        show fderiv ℝ ((f ∘ β₀) ∘ fun s : ℝ => (s, y)) 0 = _ from hderiv.hasFDerivAt.fderiv] at h
      refine (DFunLike.congr_fun h a).symm.trans ?_
      show (a • d : ℝ) = a * d
      rfl
    have hi : Injective A := (injective_iff_map_eq_zero A).2 fun v hv => by
      obtain ⟨a, b⟩ := v
      have h0 := (hA' (a, b)).symm.trans hv
      obtain ⟨h1, rfl : b = 0⟩ := Prod.mk.inj h0
      have h2 : (a * d : ℝ) = (0 : ℝ) := (hline a).symm.trans h1
      rcases mul_eq_zero.1 h2 with rfl | h
      · rfl
      · exact absurd h hd.ne'
    let A' : ℝ × E →ₗ[ℝ] ℝ × E := A.toLinearMap
    exact ⟨hi, LinearMap.surjective_of_injective (f := A') hi⟩
  have hΦl : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ Φ
      ((0 : ℝ), y) := fun y => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hint _)
    (Eventually.of_forall hΦ) (hΦb y)
  have hβl : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) J ∞ β₀ ((0 : ℝ), y) := fun y =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hint _) (Eventually.of_forall hβ) (hbij y)
  -- a neighbourhood of the level on which both maps are injective local diffeomorphisms
  set S₀ : Set (ℝ × L) := {(0 : ℝ)} ×ˢ univ with hS₀
  have hS₀c : IsCompact S₀ := isCompact_singleton.prod isCompact_univ
  have hloc : ∀ {P : ℝ × L → Prop}, (∀ y, ∀ᶠ p in 𝓝 ((0 : ℝ), y), P p) →
      ∀ᶠ p in 𝓝ˢ S₀, P p := fun h => eventually_nhdsSet_iff_forall.2 fun p hp => by
    obtain ⟨s, y⟩ := p
    obtain rfl : s = 0 := hp.1
    exact h y
  obtain ⟨T₁, hT₁, hT₁i⟩ := InjOn.exists_mem_nhdsSet (f := Φ) (s := S₀)
    (fun p hp q hq e => by
      obtain ⟨s, y⟩ := p
      obtain ⟨s', y'⟩ := q
      obtain rfl : s = 0 := hp.1
      obtain rfl : s' = 0 := hq.1
      rwa [hΦ0, hΦ0] at e) hS₀c (fun p _ => hΦ.continuous.continuousAt) fun p hp => by
    obtain ⟨s, y⟩ := p
    obtain rfl : s = 0 := hp.1
    obtain ⟨D, hD, hDeq⟩ := hΦl y
    exact ⟨D.source, D.open_source.mem_nhds hD, fun a ha b hb e =>
      D.toPartialEquiv.injOn ha hb ((hDeq ha).symm.trans (e.trans (hDeq hb)))⟩
  obtain ⟨T₂, hT₂, hT₂i⟩ := InjOn.exists_mem_nhdsSet (f := β₀) (s := S₀)
    (fun p hp q hq e => by
      obtain ⟨s, y⟩ := p
      obtain ⟨s', y'⟩ := q
      obtain rfl : s = 0 := hp.1
      obtain rfl : s' = 0 := hq.1
      exact Prod.ext rfl (hinj e)) hS₀c (fun p _ => hβ.continuous.continuousAt) fun p hp => by
    obtain ⟨s, y⟩ := p
    obtain rfl : s = 0 := hp.1
    obtain ⟨D, hD, hDeq⟩ := hβl y
    exact ⟨D.source, D.open_source.mem_nhds hD, fun a ha b hb e =>
      D.toPartialEquiv.injOn ha hb ((hDeq ha).symm.trans (e.trans (hDeq hb)))⟩
  have hall : ∀ᶠ p in 𝓝ˢ S₀, (p ∈ T₁ ∧ p ∈ T₂) ∧
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ Φ p ∧
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) J ∞ β₀ p := by
    refine (Filter.eventually_of_mem hT₁ fun p hp => hp).and
      (Filter.eventually_of_mem hT₂ fun p hp => hp) |>.and ((hloc fun y => ?_).and
        (hloc fun y => ?_))
    · obtain ⟨D, hD, hDeq⟩ := hΦl y
      filter_upwards [D.open_source.mem_nhds hD] with p hp using ⟨D, hp, hDeq⟩
    · obtain ⟨D, hD, hDeq⟩ := hβl y
      filter_upwards [D.open_source.mem_nhds hD] with p hp using ⟨D, hp, hDeq⟩
  have tube : ∀ {O : Set (ℝ × L)}, IsOpen O → S₀ ⊆ O →
      ∃ r > (0 : ℝ), ∀ p : ℝ × L, |p.1| < r → p ∈ O := fun {O} hO hsub => by
    obtain ⟨u, v, hu, -, hu0, hv, huv⟩ :=
      generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) isCompact_univ hO hsub
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
    exact ⟨r, hr, fun p hp => huv ⟨hball (by simpa [Real.dist_eq] using hp), hv trivial⟩⟩
  obtain ⟨O, hOo, hS₀O, hO⟩ := eventually_nhdsSet_iff_exists.1 hall
  obtain ⟨η, hη, hηO⟩ := tube hOo hS₀O
  set O' : Set (ℝ × L) := {p | |p.1| < η} with hO'
  have hO'o : IsOpen O' := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hP : ∀ p ∈ O', (p ∈ T₁ ∧ p ∈ T₂) ∧ _ := fun p hp => hO p (hηO p hp)
  have hΦi : InjOn Φ O' := hT₁i.mono fun p hp => (hP p hp).1.1
  have hβi : InjOn β₀ O' := hT₂i.mono fun p hp => (hP p hp).1.2
  have hΦo : IsOpen (Φ '' O') := isOpen_iff_mem_nhds.2 <| forall_mem_image.2 fun p hp => by
    obtain ⟨D, hD, hDeq⟩ := (hP p hp).2.1
    rw [hDeq hD]
    refine mem_of_superset (D.toOpenPartialHomeomorph.image_mem_nhds hD
      (inter_mem (hO'o.mem_nhds hp) (D.open_source.mem_nhds hD))) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq.1, hDeq hq.2⟩
  have hβo : IsOpen (β₀ '' O') := isOpen_iff_mem_nhds.2 <| forall_mem_image.2 fun p hp => by
    obtain ⟨D, hD, hDeq⟩ := (hP p hp).2.2
    rw [hDeq hD]
    refine mem_of_superset (D.toOpenPartialHomeomorph.image_mem_nhds hD
      (inter_mem (hO'o.mem_nhds hp) (D.open_source.mem_nhds hD))) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq.1, hDeq hq.2⟩
  obtain ⟨δ₁, hδ₁, hδ₁O⟩ := tube hΦo fun p hp => by
    obtain ⟨s, y⟩ := p
    obtain rfl : s = 0 := hp.1
    exact ⟨(0, y), by simpa [hO'] using hη, hΦ0 y⟩
  -- away from the family the function is bounded off zero
  obtain ⟨δ₂, hδ₂, hfar⟩ : ∃ δ₂ > (0 : ℝ), ∀ x ∉ β₀ '' O', δ₂ ≤ |f x| := by
    have hKc : IsCompact (β₀ '' O')ᶜ := hβo.isClosed_compl.isCompact
    rcases (β₀ '' O')ᶜ.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (by rw [← mem_compl_iff, he]; exact notMem_empty x)⟩
    obtain ⟨z, hz, hmin⟩ := hKc.exists_isMinOn hne (hf.continuous.abs.continuousOn)
    refine ⟨|f z|, abs_pos.2 fun h0 => ?_, fun x hx => hmin hx⟩
    obtain ⟨y, rfl⟩ := (hzero z).1 h0
    exact hz ⟨(0, y), by simpa [hO'] using hη, rfl⟩
  set δ := min δ₁ δ₂
  let σ : ℝ × L → ℝ := fun p => (invFunOn Φ O' p).1
  have key : ∀ p : ℝ × L, |p.1| < δ → invFunOn Φ O' p ∈ O' ∧ Φ (invFunOn Φ O' p) = p :=
    fun p hp => by
      have hm : ∃ q ∈ O', Φ q = p := hδ₁O p (hp.trans_le (min_le_left _ _))
      exact ⟨invFunOn_mem hm, invFunOn_eq hm⟩
  have hσ : ∀ p : ℝ × L, |p.1| < δ → invFunOn Φ O' p = (σ p, p.2) := fun p hp =>
    Prod.ext rfl (congrArg Prod.snd (key p hp).2 : (Φ (invFunOn Φ O' p)).2 = p.2)
  have hret : ∀ s y, |s| < η → σ (f (β₀ (s, y)), y) = s := fun s y hs =>
    congrArg Prod.fst (hΦi.leftInvOn_invFunOn (show ((s, y) : ℝ × L) ∈ O' from hs))
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨δ, η, σ, hδ, hη, fun y => ?_, fun p hp => ⟨(key p hp).1, ?_, ?_⟩, ?_, fun x hx => ?_,
    hret⟩
  · simpa [hfz] using hret 0 y (by simpa using hη)
  · have h := congrArg Prod.fst (key p hp).2
    rwa [hσ p hp] at h
  · set q := invFunOn Φ O' p with hq
    have hqO := (key p hp).1
    have hd := (hP q hqO).2.1
    have hΦq : Φ q = p := (key p hp).2
    have hopen : ∀ᶠ z in 𝓝 p, |z.1| < δ :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds hp
    have hev : (fun z : ℝ × L => β₀ (σ z, z.2)) =ᶠ[𝓝 p] β₀ ∘ hd.localInverse := by
      have h1 : ∀ᶠ z in 𝓝 p, Φ (hd.localInverse z) = z := by
        rw [← hΦq]; exact hd.localInverse_eventuallyEq_right
      have h2 : ∀ᶠ z in 𝓝 p, hd.localInverse z ∈ O' := by
        have hc : Tendsto hd.localInverse (𝓝 (Φ q)) (𝓝 (hd.localInverse (Φ q))) :=
          hd.localInverse_contMDiffAt.continuousAt
        rw [hd.localInverse_left_inv hd.localInverse_mem_target, hΦq] at hc
        exact hc (hO'o.mem_nhds hqO)
      filter_upwards [h1, h2, hopen] with z e1 e2 e3
      show β₀ (σ z, z.2) = β₀ (hd.localInverse z)
      rw [← hσ z e3]
      exact congrArg β₀ (hΦi (key z e3).1 e2 ((key z e3).2.trans e1.symm))
    have hinv : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        hd.localInverse p := hΦq ▸ hd.localInverse_isLocalDiffeomorphAt
    have hq' : hd.localInverse p = q := by
      rw [← hΦq]; exact hd.localInverse_left_inv hd.localInverse_mem_target
    exact (hinv.comp (K := J) (P := W) (g := β₀)
      (hq'.symm ▸ (hP q hqO).2.2)).congr_of_eventuallyEq hev
  · intro p hp p' hp' e
    have h := hβi ((hσ p hp) ▸ (key p hp).1) ((hσ p' hp') ▸ (key p' hp').1) e
    rw [← (key p hp).2, ← (key p' hp').2, hσ p hp, hσ p' hp', h]
  · obtain ⟨⟨s, y⟩, hs, rfl⟩ : x ∈ β₀ '' O' := by
      by_contra h
      exact absurd (hx.trans_le (min_le_right _ _)) (not_lt.2 (hfar x h))
    exact ⟨(f (β₀ (s, y)), y), hx, by rw [hret s y hs]⟩

end Manifold

end

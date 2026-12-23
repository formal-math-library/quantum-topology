/-
The relative invariants of a curve do not depend on its parametrisation.
-/
import Canon.Lemmas.EmbeddedContact.CurveImage
import Canon.Lemmas.EmbeddedContact.Intersection.Count
import Canon.Lemmas.EmbeddedContact.Reparametrisation.Sign
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# The relative invariants and the parametrisation

The relative first Chern number of a framed surface in a symplectisation and the relative
intersection number of two of them stay the same when the surfaces are parametrised anew by a
holomorphic change of parameter: sections, displaced copies and homotopies are composed with the
change, and zeros and intersections correspond to each other with their signs.

## Main results

* `EmbeddedContact.HasRelativeChernNumber.reparametrise`: the relative first Chern number.
* `EmbeddedContact.HasRelativeIntersection.reparametrise`: the relative intersection number.
-/

open scoped Manifold ContDiff Topology
open Set Filter FarFloer.Taubes GaugeAnalysis

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v u' v' : Parametrisation M}

namespace IsPuncturedReparametrisation

variable {Φ : v.Domain → u.Domain} {Ψ : u.Domain → v.Domain} {b : v.Domain}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The inverse change of parameter. -/
theorem symm (h : IsPuncturedReparametrisation u v Φ Ψ) : IsPuncturedReparametrisation v u Ψ Φ :=
  ⟨h.mem', h.mem, h.right_inv, h.left_inv, h.mdifferentiableAt', h.mdifferentiableAt, fun a ha => by
    rw [← h.map_eq _ (h.mem' a ha), h.right_inv a ha]⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a change of parameter. -/
theorem exists_hasMFDerivAt [T1Space v.Domain] (h : IsPuncturedReparametrisation u v Φ Ψ)
    (hb : b ∈ v.interior) : ∃ c : ℂ, c ≠ 0 ∧
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ b (c • ContinuousLinearMap.id ℝ ℂ) :=
  exists_hasMFDerivAt_smul_of_leftInverse (h.mdifferentiableAt b hb) (h.mdifferentiableAt' _ (h.mem b hb))
    ((v.isOpen_compl_punctures.eventually_mem hb).mono h.left_inv)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A change of parameter is smooth. -/
theorem contMDiffOn [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] [IsManifold 𝓘(ℂ) ω u.Domain]
    (h : IsPuncturedReparametrisation u v Φ Ψ) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ v.interior := fun b hb => by
  have h1 := StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn v.isOpen_compl_punctures
    (fun z hz => (h.mdifferentiableAt z hz).mdifferentiableWithinAt)
  have h2 := h1 b hb
  exact ⟨h2.1, (h2.2.restrict_scalars ℝ).of_le le_top⟩

end IsPuncturedReparametrisation

/-- **The relative first Chern number does not depend on the parametrisation.** -/
theorem HasRelativeChernNumber.reparametrise {Φ : v.Domain → u.Domain} {Ψ : u.Domain → v.Domain}
    {c : ℤ} (h : HasRelativeChernNumber α ψ u c) (hv : IsFramedSurface α ψ v)
    (hΦ : IsPuncturedReparametrisation u v Φ Ψ) : HasRelativeChernNumber α ψ v c := by
  classical
  obtain ⟨hu, s, K, hK, hKu, hs, hk, hψ, Z, hZ, ht, rfl⟩ := h
  have ⟨hD, _, hT, _⟩ := hu
  have ⟨hD', _, hT', _⟩ := hv
  have hmap : ∀ z ∈ v.interior, v.map z = u.map (Φ z) := fun z hz => (hΦ.map_eq z hz).symm
  have hZu : ∀ z ∈ Z, z ∈ u.interior ∧ s z = 0 := fun z hz => (Set.ext_iff.1 hZ z).1 hz
  have hsign : ∀ z ∈ v.interior, zeroSign α (fun z => (v.map z).2) (fun z => s (Φ z)) z =
      zeroSign α (fun z => (u.map z).2) s (Φ z) := fun z hz => by
    obtain ⟨c, hc, hd⟩ := hΦ.exists_hasMFDerivAt hz
    refine zeroSign_comp hc hd ((hs _ (hΦ.mem z hz)).contMDiffAt
      (u.isOpen_compl_punctures.mem_nhds (hΦ.mem z hz))) ?_ (.of_forall fun _ => rfl)
    filter_upwards [v.isOpen_compl_punctures.mem_nhds hz] with y hy using congrArg Prod.snd (hmap y hy)
  have hinj : Set.InjOn Ψ (Z : Set u.Domain) := fun z hz w hw e => by
    rw [← hΦ.right_inv z (hZu z hz).1, e, hΦ.right_inv w (hZu w hw).1]
  refine ⟨hv, fun z => s (Φ z), Ψ '' K, hK.image_of_continuousOn fun z hz =>
    (hΦ.mdifferentiableAt' z (hKu hz)).continuousAt.continuousWithinAt, ?_, ?_, ?_, ?_, Z.image Ψ,
    ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hΦ.mem' z (hKu hz)
  · refine (hs.comp hΦ.contMDiffOn hΦ.mem).congr fun z hz => ?_
    rw [hmap z hz]
    rfl
  · intro z hz
    have h1 := hk (Φ z) (hΦ.mem z hz)
    rwa [← hmap z hz] at h1
  · rintro z ⟨hz, hzK⟩
    have h1 := hψ (Φ z) ⟨hΦ.mem z hz, fun h => hzK ⟨Φ z, h, hΦ.left_inv z hz⟩⟩
    rwa [← hmap z hz] at h1
  · ext z
    rw [Finset.coe_image]
    refine ⟨?_, fun hz => ⟨Φ z, (Set.ext_iff.1 hZ (Φ z)).2 ⟨hΦ.mem z hz.1, hz.2⟩,
      hΦ.left_inv z hz.1⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨hΦ.mem' y (hZu y hy).1, (congrArg s (hΦ.right_inv y (hZu y hy).1)).trans (hZu y hy).2⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    rw [hsign _ (hΦ.mem' y (hZu y hy).1), hΦ.right_inv y (hZu y hy).1]
    exact ht y hy
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hsign _ (hΦ.mem' y (hZu y hy).1), hΦ.right_inv y (hZu y hy).1]

/-- A number of intersections does not depend on the parametrisations. -/
theorem IsCount.reparametrise {Φ : u'.Domain → u.Domain} {Ψ : u.Domain → u'.Domain}
    {Φ' : v'.Domain → v.Domain} {Ψ' : v.Domain → v'.Domain} [T1Space u.Domain] [T1Space v.Domain]
    [T1Space u'.Domain] [T1Space v'.Domain] {f : u.Domain → ℝ × M} {g : v.Domain → ℝ × M}
    {f' : u'.Domain → ℝ × M} {q : ℤ} (h : IsCount α f g q)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f u.interior)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g v.interior)
    (hΦ : IsPuncturedReparametrisation u u' Φ Ψ) (hΦ' : IsPuncturedReparametrisation v v' Φ' Ψ')
    (hff : ∀ z ∈ u'.interior, f' z = f (Φ z)) : IsCount α f' (fun z => g (Φ' z)) q := by
  classical
  obtain ⟨S, hS, hs, rfl⟩ := h
  have hSu : ∀ r ∈ S, (r.1 ∈ u.interior ∧ r.2 ∈ v.interior) ∧ f r.1 = g r.2 := fun r hr =>
    (Set.ext_iff.1 hS r).1 hr
  have hsign : ∀ a ∈ u'.interior, ∀ b ∈ v'.interior,
      intersectionSign α f' (fun z => g (Φ' z)) a b = intersectionSign α f g (Φ a) (Φ' b) := by
    intro a ha b hb
    obtain ⟨c, hc, hcd⟩ := hΦ.exists_hasMFDerivAt ha
    obtain ⟨d, hd, hdd⟩ := hΦ'.exists_hasMFDerivAt hb
    exact intersectionSign_comp hc hd hcd hdd
      ((hf.contMDiffAt (u.isOpen_compl_punctures.mem_nhds (hΦ.mem a ha))).mdifferentiableAt (by simp))
      ((hg.contMDiffAt (v.isOpen_compl_punctures.mem_nhds (hΦ'.mem b hb))).mdifferentiableAt (by simp))
      ((u'.isOpen_compl_punctures.eventually_mem ha).mono hff) (.of_forall fun _ => rfl)
  have hinj : Set.InjOn (Prod.map Ψ Ψ') (S : Set (u.Domain × v.Domain)) := fun r hr t ht e => by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.map_fst, Prod.map_snd] at e1 e2
    refine Prod.ext ?_ ?_
    · rw [← hΦ.right_inv _ (hSu r hr).1.1, e1, hΦ.right_inv _ (hSu t ht).1.1]
    · rw [← hΦ'.right_inv _ (hSu r hr).1.2, e2, hΦ'.right_inv _ (hSu t ht).1.2]
  have hval : ∀ r ∈ S, intersectionSign α f' (fun z => g (Φ' z)) (Ψ r.1) (Ψ' r.2) =
      intersectionSign α f g r.1 r.2 := fun r hr => by
    rw [hsign _ (hΦ.mem' _ (hSu r hr).1.1) _ (hΦ'.mem' _ (hSu r hr).1.2),
      hΦ.right_inv _ (hSu r hr).1.1, hΦ'.right_inv _ (hSu r hr).1.2]
  refine ⟨S.image (Prod.map Ψ Ψ'), ?_, fun r hr => ?_, ?_⟩
  · ext r
    rw [Finset.coe_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := hSu t ht
      refine ⟨⟨hΦ.mem' _ h1, hΦ'.mem' _ h2⟩, ?_⟩
      rw [Prod.map_fst, Prod.map_snd, hff _ (hΦ.mem' _ h1), hΦ.right_inv _ h1]
      exact h3.trans (congrArg g (hΦ'.right_inv _ h2)).symm
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨(Φ r.1, Φ' r.2), (Set.ext_iff.1 hS _).2 ⟨⟨hΦ.mem _ h1, hΦ'.mem _ h2⟩, ?_⟩, ?_⟩
      · rw [← hff _ h1, h3]
      · exact Prod.ext (hΦ.left_inv _ h1) (hΦ'.left_inv _ h2)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hr
    exact (hval t ht).trans_ne (hs t ht)
  · rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl hval

/-- **The relative intersection number does not depend on the parametrisations.** -/
theorem HasRelativeIntersection.reparametrise {Φ : u'.Domain → u.Domain} {Ψ : u.Domain → u'.Domain}
    {Φ' : v'.Domain → v.Domain} {Ψ' : v.Domain → v'.Domain} {q : ℤ}
    (h : HasRelativeIntersection α ψ u v q) (hu' : IsFramedSurface α ψ u')
    (hv' : IsFramedSurface α ψ v') (hΦ : IsPuncturedReparametrisation u u' Φ Ψ)
    (hΦ' : IsPuncturedReparametrisation v v' Φ' Ψ') : HasRelativeIntersection α ψ u' v' q := by
  obtain ⟨hu, hv, P, hP, hP0, hP1, hev⟩ := h
  have ⟨_, _, hT, hus, _⟩ := hu
  have ⟨hD, _, hT₁, _⟩ := hv
  have ⟨_, _, hT', _⟩ := hu'
  have ⟨hD', _, hT₁', _⟩ := hv'
  refine ⟨hu', hv', P, hP, hP0, hP1, hev.mono fun ε ⟨g, S, hg, hS⟩ => ?_⟩
  obtain ⟨S', hS'⟩ := IsCount.reparametrise (f' := u'.map) ⟨S, hS⟩ hus hg.1 hΦ hΦ'
    fun z hz => (hΦ.map_eq z hz).symm
  refine ⟨fun z => g (Φ' z), S', ?_, hS'⟩
  obtain ⟨hgs, K, H, hK, hKv, hH, hH01, hHK⟩ := hg
  have hmap : ∀ z ∈ v'.interior, v'.map z = v.map (Φ' z) := fun z hz => (hΦ'.map_eq z hz).symm
  refine ⟨hgs.comp hΦ'.contMDiffOn hΦ'.mem, Ψ' '' K, fun t z => H t (Φ' z),
    hK.image_of_continuousOn fun z hz =>
      (hΦ'.mdifferentiableAt' z (hKv hz)).continuousAt.continuousWithinAt, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hΦ'.mem' z (hKv hz)
  · exact hH.comp (continuousOn_fst.prodMk (hΦ'.contMDiffOn.continuousOn.comp continuousOn_snd
      fun r hr => hr.2)) fun r hr => ⟨hr.1, hΦ'.mem _ hr.2⟩
  · intro z hz
    rw [hmap z hz]
    exact hH01 _ (hΦ'.mem z hz)
  · rintro t ht z ⟨hz, hzK⟩
    rw [hmap z hz]
    exact hHK t ht _ ⟨hΦ'.mem z hz, fun h => hzK ⟨Φ' z, h, hΦ'.left_inv z hz⟩⟩

end EmbeddedContact

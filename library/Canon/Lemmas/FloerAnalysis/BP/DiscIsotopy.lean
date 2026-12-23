/-
Isotopies of a surface from families of the plane supported in disjoint discs.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.ISO.Fingers

/-!
# Isotopies in discs

A family of diffeomorphisms of the plane supported in the domain of a disc is read through the
disc as an ambient isotopy of the surface that fixes the points outside, and finitely many
disjoint discs are moved at once.

## Main results

* `FloerAnalysis.BP.IsDisc.exists_ambientIsotopy`: one disc.
* `FloerAnalysis.BP.exists_ambientIsotopy_of_discs`: disjoint discs.
-/

open Set Function
open scoped Manifold ContDiff
open FloerAnalysis.Isotopy (AmbientIsotopy)

noncomputable section

namespace FloerAnalysis.BP

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]

/-- **An isotopy in a disc.** -/
theorem IsDisc.exists_ambientIsotopy {ψ : ℂ → S} {O U : Set ℂ} (hψ : IsDisc ψ O) (hU : U ⊆ O)
    {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily U Θ) :
    ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) (ψ '' U)ᶜ, ∀ t, ∀ z ∈ O, A.map t (ψ z) = ψ (Θ t z) := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hloc : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ z := fun z hz =>
    hψ.isLocalDiffeomorphAt hz
  have hsm : ∀ {T : ℝ → ℂ → ℂ}, Manifold.IsSupportedFamily U T →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        fun p : ℝ × S => Manifold.implantOn ψ O (T p.1) p.2 := fun {T} hT => by
    obtain ⟨C, hC, hCU, hid⟩ := hT.2.2.2
    exact Manifold.contMDiff_implantOn hψ.isOpen hloc hψ.injOn hC (hCU.trans hU)
      (h := fun p : ℝ × ℂ => T p.1 p.2) hT.1 hid fun t z hz => (hT.mono hU).mapsTo t hz
  have hcomp : ∀ {T T' : ℝ → ℂ → ℂ}, Manifold.IsSupportedFamily U T → ∀ t,
      (∀ z, T' t (T t z) = z) → ∀ x,
      Manifold.implantOn ψ O (T' t) (Manifold.implantOn ψ O (T t) x) = x := by
    intro T T' hT t he x
    by_cases hx : x ∈ ψ '' O
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [Manifold.implantOn_apply hψ.injOn _ hz,
        Manifold.implantOn_apply hψ.injOn _ ((hT.mono hU).mapsTo t hz), he]
    · rw [Manifold.implantOn_of_notMem _ hx, Manifold.implantOn_of_notMem _ hx]
  have hslice : ∀ {T : ℝ → ℂ → ℂ}, Manifold.IsSupportedFamily U T → ∀ t,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Manifold.implantOn ψ O (T t)) := fun hT t =>
    (hsm hT).comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  let A : AmbientIsotopy 𝓘(ℝ, ℂ) (ψ '' U)ᶜ :=
    { map := fun t =>
        { toFun := Manifold.implantOn ψ O (Θ t)
          invFun := Manifold.implantOn ψ O (Θ' t)
          left_inv := hcomp hΘ t fun z => (hinv t z).1
          right_inv := hcomp hΘ' t fun z => (hinv t z).2
          contMDiff_toFun := hslice hΘ t
          contMDiff_invFun := hslice hΘ' t }
      contMDiff_map := hsm hΘ
      contMDiff_symm := hsm hΘ'
      map_zero := fun x => by
        show Manifold.implantOn ψ O (Θ 0) x = x
        rw [show Θ 0 = fun z => z from funext hΘ.2.1]
        exact Manifold.implantOn_id hψ.injOn x
      map_eq_self := fun t x hx =>
        Manifold.implantOn_of_notMem_image hψ.injOn (fun z hz => hΘ.eq_of_notMem t hz) hx }
  exact ⟨A, fun t z hz => Manifold.implantOn_apply hψ.injOn _ hz⟩

/-- **Isotopies in disjoint discs**, all at once. -/
theorem exists_ambientIsotopy_of_discs {n : ℕ} {ψ : Fin n → ℂ → S} {O U : Set ℂ}
    (hψ : ∀ i, IsDisc (ψ i) O) (hd : Pairwise fun i j => Disjoint (ψ i '' O) (ψ j '' O))
    (hU : U ⊆ O) {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily U Θ) :
    ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) (⋃ i, ψ i '' U)ᶜ,
      ∀ i, ∀ z ∈ O, A.map 1 (ψ i z) = ψ i (Θ 1 z) := by
  classical
  suffices h : ∀ s : Finset (Fin n), ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) (⋃ i ∈ s, ψ i '' U)ᶜ,
      ∀ i ∈ s, ∀ z ∈ O, A.map 1 (ψ i z) = ψ i (Θ 1 z) by
    obtain ⟨A, hA⟩ := h Finset.univ
    exact ⟨A.restrict (compl_subset_compl.2 (iUnion₂_subset fun i _ =>
      subset_iUnion (fun i => ψ i '' U) i)), fun i => hA i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨AmbientIsotopy.refl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s hj ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := (hψ j).exists_ambientIsotopy hU hΘ
    have h₁ : (⋃ i ∈ insert j s, ψ i '' U)ᶜ ⊆ (⋃ i ∈ s, ψ i '' U)ᶜ :=
      compl_subset_compl.2 (biUnion_subset_biUnion_left fun i hi => Finset.mem_insert_of_mem hi)
    have h₂ : (⋃ i ∈ insert j s, ψ i '' U)ᶜ ⊆ (ψ j '' U)ᶜ :=
      compl_subset_compl.2 fun x hx => mem_iUnion₂.2 ⟨j, Finset.mem_insert_self j s, hx⟩
    obtain ⟨C, hC⟩ := (A.restrict h₁).exists_trans subset_rfl (B.restrict h₂)
    refine ⟨C, fun i hi z hz => ?_⟩
    rw [(hC (ψ i z)).1]
    show B.map 1 (A.map 1 (ψ i z)) = _
    rcases eq_or_ne i j with rfl | hne
    · rw [A.map_eq_self 1 (ψ i z) fun h => ?_, hB 1 z hz]
      obtain ⟨k, hk, hkz⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hd (show i ≠ k from fun e => hj (e ▸ hk))) (mem_image_of_mem _ hz)
        (image_mono hU hkz)
    · rw [hA i ((Finset.mem_insert.1 hi).resolve_left hne) z hz]
      exact B.map_eq_self 1 _ fun h => disjoint_left.1 (hd hne)
        (mem_image_of_mem _ ((hΘ.mono hU).mapsTo 1 hz)) (image_mono hU h)

end FloerAnalysis.BP

end
